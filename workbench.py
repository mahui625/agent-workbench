#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""四 Agent 环形互审工作台（标准库零依赖）

参考架构：
- cft0808/edict：状态机 + 门下封驳（审核不通过打回重做）+ 实时看板
- getpaseo/paseo：多 provider 统一命令适配器 + 工作区隔离
- Tencent/LoopForge：人工审批闸门（超轮次 / 出错停机等人）
- crewAI / MetaGPT / LangGraph：任务依赖、共享消息池、Human-in-the-loop

核心约束：
- 每个 Agent 同一时刻最多占一项工作（执行或审核都算，单飞锁）。
- 环形互审：dsh → codebuddy → codex → doubao → dsh（按 config.json 的 review_ring）。
- 原始事实逐字落盘 tasks.jsonl（append-only），内存状态由事件回放重建。
- 每次派单带 generation 令牌；停滞重试后旧线程的结果一律丢弃，不覆盖新一轮。
"""
import argparse
import base64
import ipaddress
import hashlib
import json
import os
import queue
import re
import shutil
import socket
import subprocess
import sys
import threading
import time
import uuid
from datetime import datetime
from html.parser import HTMLParser
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import urllib.error
import urllib.request
from urllib.parse import parse_qs, quote, unquote, urlparse
from urllib.request import Request, urlopen
import doubao_desktop as DD

BASE = Path(__file__).resolve().parent
CONFIG_PATH = BASE / "config.json"
LEDGER_PATH = BASE / "tasks.jsonl"
BRIEF_PATH = BASE / "briefs.jsonl"
CHAT_PATH = BASE / "messages.jsonl"
AI_LOG_PATH = BASE / "workbench.log"
HTML_PATH = BASE / "index.html"
SETUP_HTML = BASE / "setup.html"
LOCAL_ENV_PATH = BASE / ".local.env"
AGENTS_LOCAL_PATH = BASE / "agents.local.json"
CLI_STATE_PATH = BASE / "cli.local.json"

CFG = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
AGENT_MAP = {a["id"]: a for a in CFG["agents"]}
RING = CFG["review_ring"]

LOCK = threading.RLock()
DISK_LOCK = threading.RLock()
LOG_LOCK = threading.Lock()
LOG_SEQ = 0
TASKS = {}
BRIEFS = {}
EVENTS = []
MESSAGES = []
# 内存账本有界（磁盘账本仍全量 append-only）；累计序号用于增量轮询的版本号
MEM_EVENTS_MAX = int(CFG.get("memory_events_max", 4000))
MEM_MESSAGES_MAX = int(CFG.get("memory_messages_max", 4000))
EVENT_SEQ = 0
MSG_SEQ = 0
BUSY = {aid: None for aid in AGENT_MAP}
PAUSED = True
LIVE = False
MAX_ROUNDS = int(CFG.get("max_rounds", 3))
TIMEOUT = int(CFG.get("timeout_sec", 600))
POLL = float(CFG.get("poll_interval_sec", 1.0))
STALL_SEC = int(CFG.get("stall_threshold_sec", 180))
MAX_AUTO_RETRY = int(CFG.get("max_auto_retry", 1))
PRIORITY_RANK = {"critical": 0, "high": 1, "normal": 2, "low": 3}
# 关闭模式：看板浏览器窗口关闭后自动停服并释放资源。
# 只有「曾经收到过浏览器心跳」才启用，避免无头/脚本/探测场景误停。
BROWSER_LOCK = threading.RLock()
BROWSER_TABS = {}                    # tab_id -> 最后心跳时间
BROWSER_SEEN = False
SHUTTING_DOWN = False
SRV = None
AUTO_CLOSE = bool(CFG.get("auto_close_on_browser_exit", True))
HEARTBEAT_SEC = max(1, int(CFG.get("browser_heartbeat_sec", 3)))
GRACE_SEC = max(3, int(CFG.get("browser_grace_sec", 8)))
# 工具层：产出根目录、白名单与步数上限
OUTPUT_ROOT = BASE / "output"
SHARED_ROOT = BASE / "shared"
ATTACH_ROOT = BASE / "attachments"
SHARED_PATH = BASE / "shared.jsonl"
ARTIFACT_EXT = {".md", ".txt", ".html", ".json", ".csv", ".svg", ".yaml", ".yml", ".xml", ".diff"}
CODE_EXT = ARTIFACT_EXT | {".py", ".js", ".ts", ".tsx", ".jsx", ".go", ".rs", ".java", ".c", ".h",
                           ".cpp", ".css", ".toml", ".ini", ".cfg", ".sh", ".bat", ".sql"}
ARTIFACT_MAX = 512 * 1024
SHARED_CONTEXT = bool(CFG.get("shared_context_enabled", True))
SHARED_MAX_FILES = int(CFG.get("shared_max_files", 40))
SHARED_CHAT_LINES = int(CFG.get("shared_chat_lines", 12))
SHARED_CTX_MAX = int(CFG.get("shared_context_max_chars", 9000))
SHARED_PREVIEW = int(CFG.get("shared_preview_chars", 160))
SHARED_INJECT_FILES = int(CFG.get("shared_auto_inject_files", 3))
SHARED_INJECT_CHARS = int(CFG.get("shared_auto_inject_chars", 1600))
SHARED_KEEP_LINES = int(CFG.get("shared_keep_lines", 5))
CAP_SOURCES = CFG.get("agent_capabilities", {})
MCP_TIMEOUT = int(CFG.get("mcp_timeout_sec", 25))
MCP_TOOL_CACHE_TTL = int(CFG.get("mcp_tool_cache_ttl_sec", 300))
MCP_TOOL_CACHE = {}
CAP_AUTO_DECIDE = bool(CFG.get("agent_auto_decide", True))
# 群里 @ 点名派单：点名唯一且就绪的 Agent 时直接建任务并指派，不再只记成插话。
AT_DISPATCH_ENABLED = bool(CFG.get("at_dispatch_enabled", True))
AT_DEDUP_SEC = int(CFG.get("at_dispatch_dedup_sec", 60))
_AT_MEMO = {}
_AT_MEMO_LOCK = threading.Lock()
# 外部渲染 / 3D 产物登记：复制进 output/ 后与文本成果走同一套路径锁和看板链接。
BINARY_ARTIFACT_EXT = {".png", ".jpg", ".jpeg", ".gif", ".webp", ".bmp", ".pdf",
                       ".blend", ".stl", ".obj", ".glb", ".gltf", ".mp4"}
REGISTER_MAX = int(CFG.get("register_artifact_max_mb", 32)) * 1024 * 1024
SKILL_MAX = int(CFG.get("skill_read_max_chars", 8000))
CAP_CACHE_TTL = int(CFG.get("cap_cache_ttl_sec", 60))
_CAP_CACHE = {}
_CAP_LOCK = threading.Lock()
TOOLS_ENABLED = bool(CFG.get("tools_enabled", True))
MAX_TOOL_STEPS = max(1, int(CFG.get("max_tool_steps", 4)))
WEB_TIMEOUT = int(CFG.get("web_timeout_sec", 15))
WEB_MAX = int(CFG.get("web_max_chars", 8000))
TOOL_MIN_GAP = float(CFG.get("tool_min_gap_sec", 1.2))
TOOL_CACHE_TTL = int(CFG.get("tool_cache_ttl_sec", 600))
TOOL_CACHE = {}
TOOL_CACHE_LOCK = threading.Lock()
TOOL_CACHE_MAX = int(CFG.get("tool_cache_max_entries", 256))
# 清单类磁盘扫描短 TTL 缓存；共享上下文结果按状态版本号缓存
LIST_CACHE_TTL = float(CFG.get("list_cache_ttl_sec", 2.5))
_LIST_CACHE = {}
_LIST_LOCK = threading.Lock()
CTX_CACHE_TTL = float(CFG.get("context_cache_ttl_sec", 3.0))
_CTX_CACHE = {}
_CTX_LOCK = threading.Lock()
_LAST_WEB_TS = [0.0]
# 任务级 git worktree 隔离（借鉴 Orca）：开关默认关，关掉时行为与现在完全一致。
WORKTREE_ENABLED = bool(CFG.get("worktree_enabled", False))
WORKTREE_ROOT = (BASE / str(CFG.get("worktree_root", "worktrees"))).resolve()
WORKTREE_BASE_REF = str(CFG.get("worktree_base_ref", "HEAD"))
WORKTREE_KEEP = bool(CFG.get("worktree_keep_on_done", True))
WORKTREE_TIMEOUT = 30
# 同题竞速（借鉴 Orca）：重要任务双跑比选，依赖 worktree 隔离与 ≥3 就绪 Agent。
RACE_ENABLED = bool(CFG.get("race_enabled", False))
RACE_MAX_PARALLEL = max(2, int(CFG.get("race_max_parallel", 2)))
# 额度感知派单（借鉴 Orca）：运行时状态不进账本，重启清零；全部由 quota_aware 开关控制。
QUOTA_AWARE = bool(CFG.get("quota_aware", False))
QUOTA_LOW = float(CFG.get("quota_low_threshold", 0.15))
RATE_COOLDOWN = max(10, int(CFG.get("rate_limit_cooldown_sec", 300)))
QUOTA_POLL_SEC = max(600, int(CFG.get("quota_poll_sec", 600)))
AGENT_RUNTIME = {aid: {"cooldown_until": 0.0, "last_429_at": 0.0,
                       "quota_remaining_ratio": None, "quota_checked_at": 0.0}
                 for aid in AGENT_MAP}
RUNTIME_LOCK = threading.RLock()
_RUNTIME_NOTICE = {}
_NEXT_QUOTA_SCAN = [0.0]
RATE_LIMIT_RE = re.compile(
    r"(rate.?limit|429|too many requests|quota.?exceed|限流|额度.{0,4}(用尽|不足|耗尽)|请求过于频繁|retry.after)",
    re.I)
_PRIVATE_HOST = re.compile(
    r"^(localhost|127\.|0\.|10\.|192\.168\.|169\.254\.|172\.(1[6-9]|2\d|3[01])\.|\[::1\]|::1)", re.I)


def _cached(cache, lock, key, ttl, fn):
    t = time.time()
    with lock:
        hit = cache.get(key)
        if hit and t - hit[0] < ttl:
            return hit[1]
    val = fn()
    with lock:
        cache[key] = (time.time(), val)
    return val


def invalidate_lists():
    """成果/共享/附件清单与共享上下文的磁盘缓存立即失效。"""
    with _LIST_LOCK:
        _LIST_CACHE.clear()
    with _CTX_LOCK:
        _CTX_CACHE.clear()


def tail_jsonl(path, limit, match=None):
    """从日志文件尾部按 64KB 块倒读，够 limit 条即停，不再全文件读入内存。
    返回按时间顺序（旧 → 新）的记录列表。"""
    rows = []
    p = Path(path)
    if not p.exists():
        return rows
    try:
        size = p.stat().st_size
    except OSError:
        return rows
    pending = b""
    with p.open("rb") as f:
        pos = size
        while pos > 0 and len(rows) < limit:
            step = min(65536, pos)
            pos -= step
            f.seek(pos)
            chunk = f.read(step) + pending
            lines = chunk.split(b"\n")
            pending = lines[0]
            for raw in reversed(lines[1:]):
                if not raw.strip():
                    continue
                try:
                    r = json.loads(raw.decode("utf-8"))
                except Exception:
                    continue
                if match and not match(r):
                    continue
                rows.append(r)
                if len(rows) >= limit:
                    break
        if pending.strip() and len(rows) < limit:
            try:
                r = json.loads(pending.decode("utf-8"))
                if not match or match(r):
                    rows.append(r)
            except Exception:
                pass
    rows.reverse()
    return rows


def _runtime_sig():
    """额度/冷却变化时让看板增量轮询失效（倒计时按 5s 粒度，避免每次都全量刷新）。"""
    if not QUOTA_AWARE:
        return "0"
    snap = runtime_snapshot()
    return "%d-%s" % (sum(min(d["cooldown_left"], 99999) // 5 for d in snap.values()),
                      ",".join(str(round(d["quota_ratio"] * 1000)) if d["quota_ratio"] is not None else "-1"
                               for d in snap.values()))


def state_stamp():
    """看板增量轮询版本号：覆盖事件、群聊、AI 日志、开关、桌面桥接与额度状态。"""
    try:
        d = DD.status()
        db = (int(bool(d.get("waiting"))) << 1) | int(bool(d.get("window_found")))
    except Exception:
        db = 0
    return "%d.%d.%d.%d.%d.%d.%d.%s" % (EVENT_SEQ, MSG_SEQ, LOG_SEQ,
                                          int(bool(AUTO_CLOSE)), int(bool(PAUSED)), int(bool(LIVE)),
                                          db, _runtime_sig())


def now():
    return datetime.now().astimezone().isoformat(timespec="milliseconds")


def log_event(event, task_id, data=None):
    """原始事实脱敏落盘，先写磁盘再改内存。"""
    global EVENT_SEQ
    rec = {"ts": now(), "event": event, "task_id": task_id, "data": sanitize(data or {})}
    line = json.dumps(rec, ensure_ascii=False)
    # 磁盘落盘 + 内存回放 + 播报必须在同一把调度锁内，且锁序恒为 LOCK → DISK_LOCK，
    # 否则竞速双槽的 EXEC_DONE 与派单动作会交错覆盖 race_slots。
    with LOCK:
        with DISK_LOCK:
            with LEDGER_PATH.open("a", encoding="utf-8") as f:
                f.write(line + "\n")
        EVENTS.append(rec)
        EVENT_SEQ += 1
        if len(EVENTS) > MEM_EVENTS_MAX:
            del EVENTS[:-MEM_EVENTS_MAX]
        apply_event(rec)
        emit_chat(rec)
        ai_log_from_event(rec)
    return rec


def log_brief(event, bid, data=None):
    """需求编排事件：与任务账本分文件，同样 append-only 脱敏落盘。"""
    global EVENT_SEQ
    rec = {"ts": now(), "event": event, "task_id": bid, "data": sanitize(data or {})}
    with LOCK:
        with DISK_LOCK:
            with BRIEF_PATH.open("a", encoding="utf-8") as f:
                f.write(json.dumps(rec, ensure_ascii=False) + "\n")
        EVENTS.append(rec)
        EVENT_SEQ += 1
        if len(EVENTS) > MEM_EVENTS_MAX:
            del EVENTS[:-MEM_EVENTS_MAX]
        apply_event(rec)
        emit_chat(rec)
        ai_log_from_event(rec)
    return rec


def post_chat(sender, kind, task_id, text, mentions=None, role=None):
    """群聊消息逐条落盘，按任务话题归属；sender 为具体发出者，role 为动作身份。"""
    global MSG_SEQ
    msg = {
        "ts": now(), "task_id": task_id, "from": sender,
        "kind": kind, "text": sanitize(text, 2000), "mentions": mentions or [],
    }
    if role:
        msg["role"] = role
    with DISK_LOCK:
        with CHAT_PATH.open("a", encoding="utf-8") as f:
            f.write(json.dumps(msg, ensure_ascii=False) + "\n")
    MESSAGES.append(msg)
    MSG_SEQ += 1
    if len(MESSAGES) > MEM_MESSAGES_MAX:
        del MESSAGES[:-MEM_MESSAGES_MAX]
    return msg


def desktop_reply(text, tid):
    """豆包桌面版的回答回灌群聊（桥接层回调）。"""
    return post_chat("doubao", "report", tid or "GLOBAL", text, [], role="豆包桌面版")


def desktop_prompt_from_chat(lines=8):
    """把群聊最近消息组装成给豆包桌面版的提示。"""
    tail = MESSAGES[-lines:] if MESSAGES else []
    body = "\n".join("%s：%s" % (
        AGENT_MAP.get(m.get("from"), {}).get("name", "先生" if m.get("from") == "human" else "调度器"),
        (m.get("text") or "")[:300]) for m in tail)
    return ("【工作台群聊·最近消息】\n" + body +
            "\n\n请以「豆包」身份给群里一句到几句简洁、可直接使用的回复或结论；不要寒暄，不要复述上面内容。")


def emit_chat(rec):
    """把状态机事件播报成群聊发言，零额外模型调用。"""
    ev, tid, d = rec["event"], rec["task_id"], rec["data"]
    t = TASKS.get(tid) or {}
    title = t.get("title", tid)
    nm = lambda aid: AGENT_MAP.get(aid, {}).get("name", "调度器") if aid else "调度器"
    if ev == "TASK_CREATED":
        ex = d.get("assignee")
        who = ("@" + nm(ex)) if ex else "@全体"
        bid = d.get("brief_id")
        planner = ((BRIEFS.get(bid) or {}).get("last_planner") or (BRIEFS.get(bid) or {}).get("planner")) if bid else None
        at_call = d.get("source") == "chat_at"
        who_by = "拆解官派发" if bid else ("先生 @点名派单" if at_call else "先生派发")
        post_chat(planner or "scheduler", "dispatch", tid, f"{who_by}《{title}》→ {who}",
                  [ex] if ex else [], role="点名派单" if at_call else "派单")
    elif ev == "STATE_CHANGED" and d.get("status") == "ASSIGNED":
        if "race_slots" in d:
            return                          # 竞速槽由 race_assign 单独播报，避免重复且不带错的审核人
        ex, rv = d.get("executor"), d.get("reviewer")
        post_chat("scheduler", "assign", tid,
                  f"@{nm(ex)} 接单（第 {t.get('round', 1)} 轮）；完成后交 @{nm(rv)} 审核。" +
                  (f"｜worktree {t.get('branch')}" if t.get("branch") else ""),
                  [ex, rv], role="派单")
    elif ev == "EXEC_DONE":
        ex, rv = t.get("executor"), t.get("reviewer")
        err = (d.get("error") or "").strip()
        out = (d.get("output") or "").strip()
        if err:
            post_chat(ex or "scheduler", "error", tid, f"执行异常：{err[:300]}", [ex] if ex else [], role="执行异常")
        else:
            sl = d.get("slot")
            head = ("竞速 %s 槽执行完成：" % sl) if sl else ("@%s 执行完成，请审核：" % nm(rv))
            post_chat(ex or "scheduler", "report", tid,
                      head + (out or "（无产出）")[:700], [rv] if rv else [], role="执行")
            if d.get("artifact"):
                post_chat(ex or "scheduler", "pass", tid,
                          f"产出已落盘：{d['artifact']}", [], role="成果")
    elif ev == "REVIEW_DONE":
        rv = d.get("review") or {}
        reviewer, ex = rv.get("reviewer"), rv.get("executor")
        issues = "；".join(rv.get("issues") or [])
        win = rv.get("winner")
        post_chat(reviewer or "scheduler", "review", tid,
                  f"审核结论 {rv.get('verdict')}" + (f"｜竞速胜者 {win} 槽" if win else "") +
                  f"｜{rv.get('summary', '')}" + (f"｜问题：{issues}" if issues else ""),
                  [ex] if ex else [], role="审核")
    elif ev == "RACE_WINNER":
        post_chat("scheduler", "pass", tid,
                  "竞速比选完成：%s 槽胜出（@%s）；败者产出已归档备查%s。" %
                  (d.get("slot", ""), AGENT_MAP.get(d.get("executor"), {}).get("name", "-"),
                   "：" + d["loser_artifact"] if d.get("loser_artifact") else ""),
                  [d.get("executor")] if d.get("executor") else [], role="比选")
    elif ev == "STATE_CHANGED" and d.get("status") == "REWORK_QUEUED":
        ex = d.get("assignee") or t.get("executor")
        rv = t.get("reviewer")
        post_chat(rv or "scheduler", "reject", tid,
                  f"@{nm(ex)} 审核未通过，返工（第 {t.get('round', 1)} 轮）；仍由 @{nm(rv)} 复审。", [ex] if ex else [], role="封驳")
    elif ev == "STATE_CHANGED" and d.get("status") == "DONE":
        post_chat(t.get("reviewer") or "scheduler", "pass", tid, f"《{title}》通过互审，归档完成。", [], role="闭环")
    elif ev == "STATE_CHANGED" and d.get("status") == "BLOCKED":
        post_chat(t.get("executor") or "scheduler", "gate", tid,
                  f"《{title}》人工闸门：{d.get('error', '')}｜@先生 放行或取消。", [], role="闸门")
    elif ev == "ARTIFACT_REGISTERED":
        post_chat(t.get("executor") or "scheduler", "pass", tid,
                  "外部产物已登记进成果区：%s（%d 字节）" % (d.get("path", ""), d.get("size", 0)),
                  [], role="成果")
    elif ev == "HUMAN_DECISION":
        post_chat("human", "note", tid, f"人工决策：{d.get('status')}（{d.get('note', '')}）", [], role="决策")
    elif ev == "HUMAN_NOTE":
        post_chat("human", "note", tid, d.get("text", ""), d.get("mentions") or [], role="插话")
    elif ev == "WORKTREE_MERGED":
        res, br = d.get("result"), d.get("branch", "")
        post_chat("human", "pass" if res == "OK" else "gate", tid,
                  ("分支 %s 已合并到当前工作区（人工触发）。" % br) if res == "OK" else
                  ("合并 %s 冲突，已回滚合并尝试并停在人工闸门，不自动解决冲突。%s" %
                   (br, (d.get("error") or "")[:200])), [], role="合并" if res == "OK" else "闸门")
    elif ev == "WORKTREE_CLEANED":
        res = d.get("result")
        post_chat("human", "pass" if res == "OK" else "gate", tid,
                  "worktree 清理%s：%s" % ("完成" if res == "OK" else "部分失败", d.get("reason", "")),
                  [], role="清理")
    elif ev == "BRIEF_CREATED":
        post_chat("human", "brief", tid, d.get("text", ""), [], role="需求")
    elif ev == "BRIEF_DECOMPOSING":
        pl = d.get("planner")
        if pl:
            post_chat("scheduler", "assign", tid, f"@{nm(pl)} 拆解需求，给出子任务与验收标准。", [pl], role="派单")
    elif ev == "BRIEF_DECOMPOSED":
        items = d.get("decision") or d.get("tasks") or []
        post_chat(d.get("planner") or "scheduler", "plan", tid,
                  f"需求已拆解：{d.get('summary', '')}" +
                  ("".join(f"\n  {i+1}. {x.get('title','')} → @{nm(x.get('assignee'))}" for i, x in enumerate(items)) if items else ""),
                  [x.get("assignee") for x in items if x.get("assignee")], role="拆解官")
    elif ev == "BRIEF_HUMAN_ASK":
        qs = d.get("questions") or []
        flags = d.get("risk_flags") or []
        msg = "@先生 暂停（" + str(d.get("gate_type") or "需要确认") + "）："
        if qs:
            msg += "\n" + "\n".join(f"  {i+1}. {q}" for i, q in enumerate(qs))
        if flags:
            msg += "\n  风险点：" + "；".join(flags)
        post_chat((BRIEFS.get(tid) or {}).get("planner") or "scheduler", "gate", tid, msg, [], role="闸门")
    elif ev == "BRIEF_ANSWER":
        post_chat("human", "note", tid, f"答复：{d.get('answer', '')}", [], role="答复")
    elif ev == "BRIEF_STATUS":
        st, why = d.get("status"), d.get("reason", "")
        if st == "DONE":
            label = d.get("title") or (BRIEFS.get(tid) or {}).get("text", tid)[:60]
            post_chat("scheduler", "pass", tid, f"需求《{label}》全部子任务通过互审，闭环完成。", [], role="闭环")
        elif st == "WAITING_HUMAN":
            post_chat("scheduler", "gate", tid, f"需求暂停（{d.get('gate_type') or '需人工介入'}）：{why}｜@先生 放行 / 取消 / 补充要求。", [], role="闸门")
        elif st == "CANCELLED":
            post_chat("scheduler", "reject", tid, f"需求已取消：{why}", [], role="终止")


def recompute_busy():
    """由任务 + 需求拆解状态推导每个 Agent 的忙碌锁，保证重启后一致。"""
    global BUSY
    BUSY = {aid: None for aid in AGENT_MAP}
    for x in TASKS.values():
        if x["status"] == "ASSIGNED" and x.get("race_slots"):
            # 竞速双槽各自占一个 Agent，与普通任务共用同一套单飞锁
            for s in x["race_slots"]:
                if s.get("status") == "RUNNING" and s.get("executor") in BUSY:
                    BUSY[s["executor"]] = x["id"]
        elif x["status"] == "ASSIGNED" and x.get("executor") in BUSY:
            BUSY[x["executor"]] = x["id"]
        elif x["status"] == "REVIEWING" and x.get("reviewer") in BUSY:
            BUSY[x["reviewer"]] = x["id"]
    for b in BRIEFS.values():
        if b["status"] == "DECOMPOSING" and b.get("planner") in BUSY:
            BUSY[b["planner"]] = b["id"]


def apply_event(rec):
    """事件回放：唯一的状态变更入口。"""
    ev, tid, d = rec["event"], rec["task_id"], rec["data"]
    if ev.startswith("BRIEF_"):
        b = BRIEFS.setdefault(tid, {
            "id": tid, "text": "", "status": "DECOMPOSING", "planner": None, "last_planner": None,
            "tasks": [], "questions": [], "risk_flags": [], "summary": "",
            "answer": "", "reason": "", "gate_type": "", "attachments": [], "links": [],
            "created_at": rec["ts"], "updated_at": rec["ts"],
        })
        b["updated_at"] = rec["ts"]
        if ev == "BRIEF_CREATED":
            b.update(text=d.get("text", ""), status="DECOMPOSING",
                     attachments=d.get("attachments") or [], links=d.get("links") or [])
        elif ev == "BRIEF_DECOMPOSING":
            b["planner"] = d.get("planner")
            if b["status"] != "DECOMPOSING":
                b["status"] = "DECOMPOSING"
        elif ev == "BRIEF_DECOMPOSED":
            b["last_planner"] = d.get("planner") or b.get("planner")
            b["planner"] = None
            b["tasks"] = d.get("tasks") or []
            b["questions"] = d.get("questions") or []
            b["risk_flags"] = d.get("risk_flags") or []
            b["summary"] = d.get("summary", "")
            b["status"] = "NEEDS_HUMAN" if (b["questions"] or b["risk_flags"]) else "RUNNING"
        elif ev == "BRIEF_HUMAN_ASK":
            b.update(status="NEEDS_HUMAN", questions=d.get("questions") or [], risk_flags=d.get("risk_flags") or [])
            if d.get("gate_type"):
                b["gate_type"] = d["gate_type"]
        elif ev == "BRIEF_ANSWER":
            b["answer"] = d.get("answer", "")
            b["status"] = d.get("next_status", "DECOMPOSING")
            b["gate_type"] = ""
        elif ev == "BRIEF_STATUS":
            b["status"] = d.get("status", b["status"])
            b["reason"] = d.get("reason", "")
            if d.get("gate_type"):
                b["gate_type"] = d["gate_type"]
        recompute_busy()
        return
    if ev == "TASK_CREATED":
        TASKS[tid] = {
            "id": tid,
            "title": d["title"],
            "description": d.get("description", ""),
            "assignee": d.get("assignee"),
            "status": "QUEUED",
            "round": 1,
            "executor": None,
            "reviewer": None,
            "output": "",
            "artifact": "",
            "artifacts": [],
            "review": None,
            "error": "",
            "notes": [],
            "brief_id": d.get("brief_id"),
            "deps": d.get("deps") or [],
            "priority": d.get("priority", "normal"),
            "auto_retry": 0,
            "gen": d.get("gen", ""),
            "kind": "code" if str(d.get("kind", "")).lower() == "code" else "",
            "worktree": "", "branch": "", "diff_stat": "",
            "race": bool(d.get("race")), "race_slots": [], "race_winner": "",
            "created_at": rec["ts"],
            "updated_at": rec["ts"],
        }
        return
    t = TASKS.get(tid)
    if not t:
        recompute_busy()
        return
    t["updated_at"] = rec["ts"]
    if ev == "STATE_CHANGED":
        # 新字段进账本前必须在此白名单登记；旧账本缺字段走 TASK_CREATED 默认值，回放兼容。
        for k in ("status", "executor", "reviewer", "round", "error", "assignee", "brief_id",
                  "deps", "priority", "auto_retry", "gen", "kind", "worktree", "branch",
                  "diff_stat", "race", "race_slots", "race_winner"):
            if k in d:
                t[k] = d[k]
    elif ev == "EXEC_DONE":
        slot = d.get("slot")
        if slot and t.get("race_slots"):
            slots = [dict(s) for s in t["race_slots"]]
            for s in slots:
                if s.get("slot") == slot:
                    s["status"] = "DONE"
                    s["output"] = d.get("output", "")
                    s["artifact"] = d.get("artifact", "")
                    s["gen"] = ""
                    if "diff_stat" in d:
                        s["diff_stat"] = d["diff_stat"]
                    if d.get("error"):
                        s["status"] = "FAILED"
                        s["error"] = d["error"]
            t["race_slots"] = slots
            t["output"] = "\n".join("[%s] %s" % (s.get("slot"), (s.get("output") or "")[:600])
                                    for s in slots)
        else:
            t["output"] = d.get("output", "")
            if d.get("artifact"):
                t["artifact"] = d["artifact"]
            if "error" in d:
                t["error"] = d["error"]
            if "diff_stat" in d:
                t["diff_stat"] = d["diff_stat"]
    elif ev == "RACE_WINNER":
        t["race_winner"] = d.get("slot", "")
        t["executor"] = d.get("executor")
        t["artifact"] = d.get("artifact", "")
        t["output"] = d.get("output", "")
        t["worktree"] = d.get("worktree", "")
        t["branch"] = d.get("branch", "")
        t["diff_stat"] = d.get("diff_stat", "")
    elif ev == "REVIEW_DONE":
        t["review"] = d.get("review", {})
    elif ev == "HUMAN_DECISION":
        t["status"] = d["status"]
        t["review"] = dict(t.get("review") or {}, human_note=d.get("note", ""))
    elif ev == "ARTIFACT_REGISTERED":
        arts = list(t.get("artifacts") or [])
        arts.append({"path": d.get("path", ""), "size": d.get("size", 0),
                     "source": d.get("source", "")})
        t["artifacts"] = arts[-20:]
    elif ev == "HUMAN_NOTE":
        t.setdefault("notes", []).append(d.get("text", ""))
    recompute_busy()


def replay():
    global EVENT_SEQ, MSG_SEQ
    # 三本账本各自独立回放：不能因为 tasks.jsonl 不存在就跳过群聊/需求账本，
    # 否则重启后 MESSAGES 为空，共享广播与群聊要点会从上下文里丢失。
    recover = []
    if LEDGER_PATH.exists():
        for line in LEDGER_PATH.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            EVENTS.append(rec)
            EVENT_SEQ += 1
            apply_event(rec)
    if BRIEF_PATH.exists():
        for line in BRIEF_PATH.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError:
                continue
            EVENTS.append(rec)
            EVENT_SEQ += 1
            apply_event(rec)
    if CHAT_PATH.exists():
        for line in CHAT_PATH.read_text(encoding="utf-8").splitlines():
            if not line.strip():
                continue
            try:
                MESSAGES.append(json.loads(line))
                MSG_SEQ += 1
            except json.JSONDecodeError:
                pass
    if len(EVENTS) > MEM_EVENTS_MAX:
        del EVENTS[:-MEM_EVENTS_MAX]
    if len(MESSAGES) > MEM_MESSAGES_MAX:
        del MESSAGES[:-MEM_MESSAGES_MAX]
    # 重启时把中断中的需求拆解回退到可继续状态
    for b in BRIEFS.values():
        if b["status"] == "DECOMPOSING" and b.get("planner"):
            log_brief("BRIEF_DECOMPOSING", b["id"], {"planner": None, "reason": "服务重启，重新分配拆解 Agent"})
            log_brief("BRIEF_STATUS", b["id"], {"status": "QUEUED_BRIEF", "reason": "服务重启，等待重新拆解"})
    # 重启时把中断中的任务回退到可继续状态，避免僵死
    for t in TASKS.values():
        if t["status"] == "ASSIGNED":
            recover.append((t["id"], "QUEUED", t.get("executor")))
        elif t["status"] == "REVIEWING":
            recover.append((t["id"], "REVIEW_WAIT", t.get("executor")))
    for tid, status, executor in recover:
        d = {"status": status, "executor": executor if status == "QUEUED" else None,
             "reviewer": None, "gen": "", "error": "服务重启，自动回退后继续"}
        t = TASKS.get(tid) or {}
        if status == "QUEUED" and t.get("race_slots"):
            # 竞速双槽从账本恢复：运行中的槽退回待派，避免重启后 BUSY 锁僵死
            slots = [dict(s) for s in t["race_slots"]]
            for s in slots:
                if s.get("status") == "RUNNING":
                    s["status"] = "PENDING"
                    s["gen"] = ""
            d["race_slots"] = slots
        log_event("STATE_CHANGED", tid, d)
        log_event("RECOVERED", tid, {"status": status})
    # worktree 路径从账本恢复；目录不在时停在人工闸门，绝不静默重建
    if WORKTREE_ENABLED:
        for t in list(TASKS.values()):
            if t.get("kind") != "code" or t["status"] in ("DONE", "CANCELLED"):
                continue
            wts = ([s.get("worktree") for s in (t.get("race_slots") or [])]
                   if t.get("race_slots") else [t.get("worktree")])
            if any(w and not Path(w).is_dir() for w in wts):
                log_event("STATE_CHANGED", t["id"], {
                    "status": "BLOCKED", "gen": "",
                    "error": "worktree 目录在服务重启后不存在，停在人工闸门，不静默重建"})
                hold_brief_for_task(t["id"])


def change_state(tid, status, **kw):
    d = {"status": status}
    d.update(kw)
    log_event("STATE_CHANGED", tid, d)


def pick_executor(task):
    """按指定人或轮询挑一个空闲且已就绪的 Agent。"""
    ids = ready_ids()
    if not ids:
        return None
    if task.get("assignee"):
        aid = task["assignee"]
        if aid not in ids:
            if QUOTA_AWARE and cooling(aid):
                runtime_notice("spec-cool-" + aid,
                               "任务指定 @%s，但它限流冷却中（%ds 后恢复，预计 %s）：尊重指定，不静默改派。" % (
                                   AGENT_MAP[aid]["name"], cooldown_left(aid),
                                   datetime.fromtimestamp(time.time() + cooldown_left(aid)).strftime("%H:%M:%S")),
                               task.get("id"))
            return None
        return aid if BUSY[aid] is None else None
    if QUOTA_AWARE and any(runtime_of(a)["quota_remaining_ratio"] is not None or cooling(a) for a in ids):
        ids = sorted(ids, key=_exec_rank)     # 有真实额度/冷却数据才排序；全无数据时保持原轮询
    start = (EVENT_SEQ + sum(1 for t in TASKS.values() if t["status"] == "DONE")) % len(ids)
    for i in range(len(ids)):
        aid = ids[(start + i) % len(ids)]
        if BUSY[aid] is None:
            return aid
    return None


def build_cmd(agent, prompt, out_file=None):
    parts = list(agent["cmd_prefix"])
    mode = agent.get("prompt_via", "arg")
    if mode == "stdin_arg":
        parts.append(agent.get("stdin_flag", "-"))
    else:
        p = prompt[:4000]
        if len(prompt) > 4000:
            # 让 Agent 明确知道要求被截断，而不是误以为需求只有 4000 字
            p += "\n[工作台提示：任务描述超过 4000 字，命令行传参已截断；完整要求以看板任务与群聊为准]"
        parts.append(p)
    if out_file and agent.get("out_flag"):
        parts.extend([agent["out_flag"], str(out_file)])
    return subprocess.list2cmdline(parts)


def load_local_env():
    """只从本机 .local.env 读取凭证，绝不写入项目配置或对外发送。"""
    cfg = {}
    if LOCAL_ENV_PATH.exists():
        for line in LOCAL_ENV_PATH.read_text(encoding="utf-8").splitlines():
            if "=" in line and not line.strip().startswith("#"):
                k, v = line.split("=", 1)
                cfg[k.strip()] = v.strip()
    return cfg


def load_agents_local():
    """本机逐 Agent 覆盖配置（key/base/model），不写入 config.json。"""
    if AGENTS_LOCAL_PATH.exists():
        try:
            d = json.loads(AGENTS_LOCAL_PATH.read_text(encoding="utf-8"))
            return d if isinstance(d, dict) else {}
        except Exception:
            return {}
    return {}


def save_agents_local(data):
    AGENTS_LOCAL_PATH.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    try:
        AGENTS_LOCAL_PATH.chmod(0o600)
    except Exception:
        pass
    invalidate_keys()


# 脱敏闸门每条字符串都要遍历 Key 列表：按两个凭证文件的 mtime_ns+size 缓存，
# 避免一次任务几百次磁盘读（且原本发生在调度锁内）。
_KEYS_CACHE = {"sig": None, "keys": []}
_KEYS_LOCK = threading.Lock()


def _keys_sig():
    sig = []
    for p in (LOCAL_ENV_PATH, AGENTS_LOCAL_PATH):
        try:
            st = p.stat()
            sig.append((st.st_mtime_ns, st.st_size))
        except OSError:
            sig.append((0, 0))
    return tuple(sig)


def invalidate_keys():
    with _KEYS_LOCK:
        _KEYS_CACHE["sig"] = None


def all_local_keys():
    """收集所有本地 Key，用于错误信息统一脱敏；结果按文件指纹缓存。"""
    with _KEYS_LOCK:
        sig = _keys_sig()
        if _KEYS_CACHE["sig"] != sig:
            keys = {load_local_env().get("WORKBENCH_API_KEY", "")}
            for ov in load_agents_local().values():
                if isinstance(ov, dict) and ov.get("key"):
                    keys.add(ov["key"])
            _KEYS_CACHE.update(sig=sig, keys=[k for k in keys if k])
        return list(_KEYS_CACHE["keys"])


SECRET_PATTERNS = [
    (re.compile(r"\bsk-[A-Za-z0-9_-]{8,}"), "[REDACTED_API_KEY]"),
    (re.compile(r"\bbce-v3/[A-Za-z0-9_-]{8,}"), "[REDACTED_API_KEY]"),
    (re.compile(r"\btp-[A-Za-z0-9_-]{8,}"), "[REDACTED_API_KEY]"),
    (re.compile(r"eyJ[A-Za-z0-9_-]{16,}\.[A-Za-z0-9_-]{16,}\.[A-Za-z0-9_-]+"), "[REDACTED_JWT]"),
    (re.compile(r"(?i)(bearer\s+)[A-Za-z0-9._~+/=-]{8,}"), "[REDACTED]"),
    (re.compile(r"(?i)(api[\s_-]?key\s*[:：]\s*)\*{2,}[A-Za-z0-9_-]{2,8}"), r"\1[REDACTED]"),
    (re.compile(r"(?i)((?:api[\s_-]?key|access[_-]?token|auth[_-]?token|secret|password|authorization)\s*[:=：]\s*[\"']?)[^\s\"',&}]+"), r"\1[REDACTED]"),
    (re.compile(r"(?i)([?&](?:key|token|api_key|access_token)=)[^&\s\"']+"), r"\1[REDACTED]"),
]


def sanitize(obj, max_len=4000):
    """统一脱敏闸门：所有落盘/展示/日志文本必经此处。"""
    if isinstance(obj, dict):
        return {str(k): sanitize(v, max_len) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [sanitize(x, max_len) for x in obj]
    if not isinstance(obj, str):
        return obj
    s = obj
    for k in sorted(all_local_keys(), key=len, reverse=True):
        s = s.replace(k, "[REDACTED]")
    for pat, repl in SECRET_PATTERNS:
        s = pat.sub(repl, s)
    if len(s) > max_len:
        s = s[:max_len] + "...[TRUNCATED]"
    return s


def redact(text):
    return sanitize(str(text), 2000)


def ai_log(level, event, task_id=None, agent=None, role=None, summary="", **extra):
    """AI 可读结构化日志：每行一个自包含 JSON，时间戳精确到毫秒，全部脱敏。"""
    global LOG_SEQ
    ts = now()
    rec = {"v": 1, "ts": ts, "epoch_ms": int(datetime.now().astimezone().timestamp() * 1000),
           "level": level, "event": event, "backend": CFG.get("backend", "cli")}
    if task_id:
        rec["task_id"] = task_id
    if agent:
        rec["agent"] = agent
        rec["agent_name"] = AGENT_MAP.get(agent, {}).get("name", agent)
    if role:
        rec["role"] = role
    for k, v in extra.items():
        if v is not None:
            rec[k] = sanitize(v, 1200)
    rec["summary"] = sanitize(str(summary), 600)
    with LOG_LOCK:
        LOG_SEQ += 1
        rec["seq"] = LOG_SEQ
        with DISK_LOCK:
            with AI_LOG_PATH.open("a", encoding="utf-8") as f:
                f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    return rec


def ai_log_from_event(rec):
    """把状态机事件转成 AI 分析友好的标准化日志条目。"""
    ev, tid, d = rec["event"], rec["task_id"], rec["data"]
    t = TASKS.get(tid) or {}
    base = {"task_id": tid, "round": t.get("round"), "title": t.get("title")}
    if ev == "TASK_CREATED":
        who = "调度官拆解派发子任务" if d.get("brief_id") else "先生派发任务"
        ai_log("INFO", ev, tid, summary=f"{who}《{t.get('title', tid)}》",
               status="QUEUED", result="CREATED",
               context={**base, "assignee": d.get("assignee"), "brief_id": d.get("brief_id"),
                        "kind": d.get("kind"), "race": d.get("race")})
    elif ev == "STATE_CHANGED":
        st = d.get("status")
        lv = "ERROR" if st == "BLOCKED" else ("WARN" if st in ("REWORK_QUEUED", "CANCELLED") else "INFO")
        res = {"DONE": "PASS", "BLOCKED": "BLOCKED", "REWORK_QUEUED": "REJECT",
               "CANCELLED": "CANCELLED", "ASSIGNED": "DISPATCHED"}.get(st, st)
        who = d.get("executor") or d.get("reviewer") or t.get("executor")
        summary = d.get("error") or f"任务状态流转至 {st}"
        ai_log(lv, "STATE_" + str(st), tid, agent=who, status=st, result=res,
               summary=summary, context={**base, "executor": d.get("executor"), "reviewer": d.get("reviewer")})
    elif ev == "EXEC_DONE":
        err = (d.get("error") or "").strip()
        out = (d.get("output") or "").strip()
        ok = not err
        ai_log("INFO" if ok else "ERROR", ev, tid, agent=t.get("executor"), role="executor",
               result="OK" if ok else "ERROR",
               summary=(err or out)[:400] or "（无产出）",
               metrics={"output_chars": len(out), "error_chars": len(err)},
               context={**base, "slot": d.get("slot"), "diff_stat": (d.get("diff_stat") or "")[:300]})
    elif ev == "REVIEW_DONE":
        rv = d.get("review") or {}
        v = rv.get("verdict")
        lv = "WARN" if v == "REJECT" else ("ERROR" if v == "UNKNOWN" else "INFO")
        ai_log(lv, ev, tid, agent=rv.get("reviewer"), role="reviewer", result=v,
               summary=rv.get("summary") or rv.get("error") or "审核完成",
               context={**base, "score": rv.get("score"), "issues_count": len(rv.get("issues") or []),
                        "parse": rv.get("parse"), "reviewer": rv.get("reviewer"), "executor": rv.get("executor")})
    elif ev == "HUMAN_NOTE":
        ai_log("INFO", ev, tid, agent="human", role="human", result="NOTE",
               summary=d.get("text", ""), context={**base, "mentions": d.get("mentions") or []})
    elif ev == "HUMAN_DECISION":
        ai_log("INFO", ev, tid, agent="human", role="human", result=d.get("status"),
               summary=d.get("note") or "人工决策", context=base)
    elif ev == "BRIEF_CREATED":
        ai_log("INFO", ev, tid, agent="human", role="human", result="CREATED",
               summary=d.get("text", ""), context={"brief_id": tid, "status": "DECOMPOSING"})
    elif ev == "BRIEF_DECOMPOSING":
        ai_log("INFO", ev, tid, agent=d.get("planner"), role="planner",
               result="ASSIGNED" if d.get("planner") else "RELEASED",
               summary="分配拆解官" if d.get("planner") else "释放拆解官单飞锁",
               context={"brief_id": tid, "planner": d.get("planner")})
    elif ev == "BRIEF_DECOMPOSED":
        ai_log("INFO" if not (d.get("questions") or d.get("risk_flags")) else "WARN", ev, tid,
               agent=d.get("planner"), role="planner", result="DECOMPOSED",
               summary=d.get("summary", ""),
               context={"brief_id": tid, "subtask_count": len(d.get("tasks") or []),
                        "questions": d.get("questions") or [], "risk_flags": d.get("risk_flags") or [],
                        "assignees": [x.get("assignee") for x in (d.get("tasks") or [])]})
    elif ev == "BRIEF_HUMAN_ASK":
        ai_log("WARN", ev, tid, agent="human", role="gate", result="WAITING_HUMAN",
               summary="; ".join((d.get("questions") or []) + (d.get("risk_flags") or [])) or "需要先生确认",
               context={"brief_id": tid, "questions": d.get("questions") or [], "risk_flags": d.get("risk_flags") or []})
    elif ev == "BRIEF_ANSWER":
        ai_log("INFO", ev, tid, agent="human", role="human", result="ANSWERED",
               summary=d.get("answer", ""), context={"brief_id": tid, "next_status": d.get("next_status")})
    elif ev == "BRIEF_STATUS":
        st = d.get("status")
        ai_log("WARN" if st in ("WAITING_HUMAN", "CANCELLED") else "INFO", ev, tid, result=st,
               summary=d.get("reason") or f"需求状态流转至 {st}", context={"brief_id": tid, "status": st})
    elif ev == "RACE_WINNER":
        ai_log("INFO", ev, tid, agent=d.get("executor"), role="executor", result="WINNER",
               summary=d.get("summary") or ("竞速 %s 槽胜出" % d.get("slot", "")),
               context={**base, "slot": d.get("slot"), "artifact": d.get("artifact"),
                        "loser_artifact": d.get("loser_artifact"), "branch": d.get("branch"),
                        "score_a": d.get("score_a"), "score_b": d.get("score_b")})
    elif ev in ("WORKTREE_MERGED", "WORKTREE_CLEANED"):
        res = d.get("result")
        ai_log("ERROR" if res == "CONFLICT" else ("WARN" if res != "OK" else "INFO"), ev, tid,
               agent="human", role="human", result=res,
               summary=(d.get("error") or d.get("reason") or ("分支 " + str(d.get("branch") or "")))[:300],
               context={**base, "branch": d.get("branch"), "branches": d.get("branches"),
                        "stat": (d.get("stat") or "")[:300], "by": d.get("by")})
    else:
        ai_log("INFO", ev, tid, summary=json.dumps(d, ensure_ascii=False)[:300], context=base)


# ---------- CLI 直连就绪：/login 引导 + reg.exe 放行引导（只做引导，不改安全中心） ----------

def load_cli_state():
    """先生手动确认的 CLI 就绪项，仅本机布尔状态，绝不含任何凭证。"""
    if CLI_STATE_PATH.exists():
        try:
            d = json.loads(CLI_STATE_PATH.read_text(encoding="utf-8"))
            return d if isinstance(d, dict) else {}
        except Exception:
            pass
    return {}


def cli_login_command():
    """WorkBuddy CLI 的交互式启动命令（进去后输入 /login）。"""
    pre = AGENT_MAP.get("codebuddy", {}).get("cmd_prefix", [])
    if len(pre) >= 2:
        return '"%s" "%s"' % (pre[0], pre[1])
    return ""


def cli_readiness():
    """只读汇总 CLI 直连三步就绪状态；不执行 CLI、不读注册表、不碰安全中心。"""
    st = load_cli_state()
    backend = CFG.get("backend", "cli")
    agents = []
    for a in CFG["agents"]:
        pre = a.get("cmd_prefix", [])
        targets = pre[:2] if a["id"] == "codebuddy" and len(pre) >= 2 else pre[:1]
        agents.append({"id": a["id"], "name": a["name"],
                       "exe_ok": bool(pre) and all(Path(x).exists() for x in targets),
                       "exe": pre[0] if pre else ""})
    steps = [
        {"key": "reg_allowed", "done": bool(st.get("reg_allowed")),
         "label": "放行 reg.exe",
         "where": "安全中心 → 命令安全 → 程序黑名单 → 移除 reg.exe",
         "why": "WorkBuddy CLI 启动时会读注册表，命中黑名单即被拦截。此项只能由先生在安全中心手动移除，工作台不修改、不重试、不绕过。"},
        {"key": "logged_in", "done": bool(st.get("logged_in")),
         "label": "完成 /login", "cmd": cli_login_command(),
         "why": "在终端运行该命令进入交互界面，输入 /login 登录一次；登录态属于先生的账号，工作台不代登、不保存凭据。"},
        {"key": "backend_cli", "done": backend == "cli",
         "label": "切到 CLI 后端",
         "why": "切到 cli 后 do_execute 走 run_agent → build_cmd → 各 CLI 本体，原生 skill / MCP 由各自 CLI 加载；未配 CLI 命令的 Agent（如豆包）自动不参与派单与互审。"},
    ]
    return {"backend": backend, "steps": steps, "agents": agents,
            "ready": all(x["done"] for x in steps),
            "login_cmd": cli_login_command(),
            "note": "两项人工步骤由先生完成并确认；工作台只记录布尔状态，不检测也不修改安全中心配置。"}


def launch_cli_login():
    """在先生桌面新开一个可见终端，进入 codebuddy 交互界面供其输入 /login。"""
    cmd = cli_login_command()
    if not cmd:
        return False, "未找到 WorkBuddy CLI 启动路径"
    try:
        if os.name != "nt":
            return False, "仅 Windows 支持一键拉起"
        full = 'start "WorkBuddy CLI 登录" cmd /k %s' % cmd
        subprocess.Popen(full, shell=True, cwd=str(AGENT_MAP["codebuddy"].get("cwd", BASE)),
                         stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL,
                         stderr=subprocess.DEVNULL,
                         creationflags=getattr(subprocess, "CREATE_NEW_CONSOLE", 0))
        ai_log("INFO", "CLI_LOGIN_LAUNCH", "", result="OK", summary="已拉起交互式登录终端",
               context={"cmd": cmd})
        return True, cmd
    except Exception as e:
        return False, "拉起失败：%s（可手动复制命令到终端执行）" % e


def effective_api_config(agent_id):
    """全局默认 + 单 Agent 覆盖；未填字段自动沿用全局。"""
    env = load_local_env()
    ov = load_agents_local().get(agent_id) or {}
    if not isinstance(ov, dict):
        ov = {}
    return {
        "key": ov.get("key") or env.get("WORKBENCH_API_KEY", ""),
        "base": (ov.get("base") or env.get("WORKBENCH_API_BASE", "https://api.deepseek.com/v1")).rstrip("/"),
        "model": ov.get("model") or env.get("WORKBENCH_API_MODEL", "deepseek-chat"),
        "custom": bool(ov.get("key") or ov.get("base") or ov.get("model")),
        "custom_keys": [k for k in ("key", "base", "model") if ov.get(k)],
    }


# ---------- 额度感知派单：限流冷却 + 低频额度查询 + 派单排序 ----------

def runtime_of(aid):
    with RUNTIME_LOCK:
        return AGENT_RUNTIME.setdefault(aid, {
            "cooldown_until": 0.0, "last_429_at": 0.0,
            "quota_remaining_ratio": None, "quota_checked_at": 0.0})


def cooling(aid, ts=None):
    if not QUOTA_AWARE:
        return False
    return runtime_of(aid)["cooldown_until"] > (time.time() if ts is None else ts)


def cooldown_left(aid):
    return max(0, int(runtime_of(aid)["cooldown_until"] - time.time()))


def runtime_notice(key, text, tid="GLOBAL", seconds=60):
    """群聊播报节流：冷却/降级提示每 60 秒最多一次，不刷屏。"""
    ts = time.time()
    with RUNTIME_LOCK:
        if ts - _RUNTIME_NOTICE.get(key, 0) < seconds:
            return False
        _RUNTIME_NOTICE[key] = ts
    post_chat("scheduler", "gate", tid or "GLOBAL", text, [], role="额度")
    return True


def note_rate_limit(aid, retry_after=None, source="api", tid=None):
    """429 / CLI 限流关键词触发：记冷却、写 AI 日志、群聊明示。零额外接口调用。"""
    if not QUOTA_AWARE or aid not in AGENT_MAP:
        return
    sec = RATE_COOLDOWN
    if retry_after:
        try:
            sec = max(10, min(int(float(str(retry_after).strip())), 3600))
        except (TypeError, ValueError):
            sec = RATE_COOLDOWN
    ts = time.time()
    with RUNTIME_LOCK:
        rt = runtime_of(aid)
        was = rt["cooldown_until"] > ts
        rt["cooldown_until"] = ts + sec
        rt["last_429_at"] = ts
    ai_log("WARN", "RATE_LIMIT", tid, agent=aid, result="COOLDOWN",
           summary="%s 触发限流，冷却 %ds" % (AGENT_MAP[aid]["name"], sec),
           context={"source": source, "cooldown_sec": sec, "retry_after": retry_after})
    if not was:
        runtime_notice("cool-" + aid,
                       "@%s 触发限流，暂停派单 %ds（预计 %s 恢复）；任务自动改派其他 Agent。" % (
                           AGENT_MAP[aid]["name"], sec,
                           datetime.fromtimestamp(ts + sec).strftime("%H:%M:%S")), tid)


def _json_path(obj, path):
    cur = obj
    for seg in str(path or "").split("."):
        if isinstance(cur, dict):
            cur = cur.get(seg)
        elif isinstance(cur, list) and seg.isdigit() and int(seg) < len(cur):
            cur = cur[int(seg)]
        else:
            return None
        if cur is None:
            return None
    return cur


def quota_probe(aid):
    """可选主动查额度：仅 setup 里为该 Agent 配了 quota_url 才启用，≥10 分钟一次。

    agents.local.json 支持 quota_url + quota_ratio_path（直接返回 0~1），
    或 quota_remaining_path + quota_total_path（相除）；查不到就保持 None，不误判。
    """
    if not QUOTA_AWARE or aid not in AGENT_MAP:
        return None
    ov = load_agents_local().get(aid) or {}
    if not isinstance(ov, dict) or not str(ov.get("quota_url") or "").strip():
        return None
    rt = runtime_of(aid)
    with RUNTIME_LOCK:
        if time.time() - (rt["quota_checked_at"] or 0) < QUOTA_POLL_SEC:
            return rt["quota_remaining_ratio"]
        rt["quota_checked_at"] = time.time()     # 先占位，避免一轮 tick 并发重复探测
    u, e = _safe_url(ov["quota_url"])
    if e:
        ai_log("WARN", "QUOTA_CHECK", agent=aid, result="BLOCKED", summary=e)
        return None
    cfg = effective_api_config(aid)
    req = Request(u, headers={"Authorization": "Bearer " + cfg["key"]}, method="GET")
    try:
        opener = urllib.request.build_opener(_SafeRedirect)
        with opener.open(req, timeout=8) as f:
            obj = json.loads(f.read(16384).decode("utf-8", "replace"))
        ratio = _json_path(obj, ov.get("quota_ratio_path"))
        if ratio is None and ov.get("quota_remaining_path"):
            rem = _json_path(obj, ov["quota_remaining_path"])
            tot = _json_path(obj, ov.get("quota_total_path"))
            ratio = float(rem) / float(tot) if rem is not None and tot else None
        ratio = max(0.0, min(1.0, float(ratio))) if ratio is not None else None
    except Exception as ex:
        ai_log("WARN", "QUOTA_CHECK", agent=aid, result="UNAVAILABLE",
               summary=redact(str(ex)[:180]), context={"host": urlparse(u).netloc})
        return None
    with RUNTIME_LOCK:
        rt["quota_remaining_ratio"] = ratio
    ai_log("INFO", "QUOTA_CHECK", agent=aid, result="OK" if ratio is not None else "NO_DATA",
           summary="额度剩余 %s" % ("%.0f%%" % (ratio * 100) if ratio is not None else "无数据"),
           context={"host": urlparse(u).netloc, "ratio": ratio})
    return ratio


def runtime_snapshot():
    """给看板 / setup / 拆解官的只读快照：无数据不造假数字。"""
    ts = time.time()
    out = {}
    for aid in AGENT_MAP:
        rt = runtime_of(aid)
        out[aid] = {
            "cooldown_left": max(0, int(rt["cooldown_until"] - ts)) if QUOTA_AWARE else 0,
            "cooling": cooling(aid, ts),
            "quota_ratio": rt["quota_remaining_ratio"] if QUOTA_AWARE else None,
            "quota_low": (isinstance(rt["quota_remaining_ratio"], (int, float))
                          and rt["quota_remaining_ratio"] < QUOTA_LOW) if QUOTA_AWARE else False,
            "last_429_at": rt["last_429_at"] if QUOTA_AWARE else 0,
        }
    return out


def agent_status_line():
    """拆解官提示行：各 Agent 就绪 / 冷却 / 额度低。"""
    if not QUOTA_AWARE:
        return ""
    snap = runtime_snapshot()
    parts = []
    for aid in AGENT_MAP:
        d = snap[aid]
        st = "冷却中 %ds" % d["cooldown_left"] if d["cooling"] else (
            "额度低 %.0f%%" % (d["quota_ratio"] * 100) if d["quota_low"] else
            ("额度 %.0f%%" % (d["quota_ratio"] * 100) if d["quota_ratio"] is not None else "已就绪"))
        parts.append("%s:%s" % (aid, st))
    return "【Agent 当前状态】" + "；".join(parts) + "；请优先把任务分派给已就绪、额度充足者。\n"


def _exec_rank(aid):
    """派单排序键：冷却 > 额度低 > 近期 429 > 剩余比例高者优先。

    ratio 为 None（查不到额度）取 0，既不因未知被惩罚，也不凭空获得比已知高额度者更优的位置。
    """
    if not QUOTA_AWARE:
        return (0, 0, 0.0, aid)
    rt = runtime_of(aid)
    r = rt["quota_remaining_ratio"]
    pen = 2 if cooling(aid) else (1 if (isinstance(r, (int, float)) and r < QUOTA_LOW) else 0)
    recent = 1 if (rt["last_429_at"] and time.time() - rt["last_429_at"] < 3600) else 0
    return (pen, recent, -(r if isinstance(r, (int, float)) else 0.0), aid)


def agent_ready(aid):
    """该 Agent 在当前通道是否真能干活；未就绪者不参与派单 / 互审 / 拆解。"""
    a = AGENT_MAP.get(aid)
    if not a:
        return False
    if CFG.get("backend") == "cli":
        return bool(a.get("cmd_prefix"))
    c = effective_api_config(aid)
    if not c.get("key"):
        return False
    if a.get("requires_own_api"):
        ov = load_agents_local().get(aid) or {}
        if not isinstance(ov, dict):
            return False
        if a.get("free_tier"):
            # 免费额度线路也必须有自己的免费 Key，不能拿共用 Key 冒充方舟
            return bool(str(ov.get("key") or "").strip())
        return bool(str(ov.get("key") or "").strip() or str(ov.get("base") or "").strip())
    return True


def ready_ids():
    r = [a["id"] for a in CFG["agents"] if agent_ready(a["id"])]
    if not r and not LIVE:
        # DRY-RUN 演示无需真实凭据，降级为全员，保证拆解/派单/互审仍能跑通
        return [a["id"] for a in CFG["agents"]]
    if QUOTA_AWARE and r:
        free = [a for a in r if not cooling(a)]
        if free:
            return free
        # 全冷却不排除、不丢任务、不死等，只明示一次
        runtime_notice("all-cooling",
                       "全部就绪 Agent 处于限流冷却中（最长 %ds）：不丢任务，照常派单并等待自动恢复。" %
                       max(cooldown_left(a) for a in r))
    return r


def ring_next(aid):
    """沿审核环找下一位在调度池里的 Agent（跳过未接入者，绝不自己审自己）。"""
    if aid not in RING:
        return None
    pool = set(ready_ids())
    cur, seen = aid, set()
    for _ in range(len(RING) + 1):
        cur = RING.get(cur)
        if not cur or cur == aid or cur in seen:
            return None
        seen.add(cur)
        if cur in pool:
            return cur
    return None


def agent_ready_note(aid):
    a = AGENT_MAP.get(aid) or {}
    if agent_ready(aid):
        return "已就绪"
    if CFG.get("backend") == "cli":
        return "CLI 通道：无对应命令"
    if a.get("requires_own_api"):
        if a.get("free_tier"):
            try:
                ds = DD.status()
                if ds.get("window_found") and ds.get("enabled"):
                    return "桌面版已进群聊；自动派单还需方舟免费 Key"
            except Exception:
                pass
            return "待接入：方舟免费额度，领免费 Key 即用（不收费）"
        return "待接入：需在 /setup 单独配置专属线路与 Key"
    return "待接入：缺 API Key"


def api_ping(key, base, model):
    """真实连通测试：返回 (ok, reply_or_error)。"""
    test = json.dumps({
        "model": model, "max_tokens": 16,
        "messages": [{"role": "user", "content": "只回复两个字：可用"}],
    }).encode("utf-8")
    req = Request(base.rstrip("/") + "/chat/completions", data=test, headers={
        "Authorization": "Bearer " + key, "Content-Type": "application/json",
    }, method="POST")
    host = urlparse(base).netloc
    t0 = time.perf_counter()
    def _log(ok, result, summary, status=None):
        ai_log("INFO" if ok else "ERROR", "CONFIG_TEST", result=result, summary=summary,
               duration_ms=int((time.perf_counter() - t0) * 1000),
               context={"host": host, "model": model, "http_status": status, "key_present": True})
    try:
        with urlopen(req, timeout=30) as f:
            data = json.loads(f.read().decode("utf-8", "replace"))
        reply = ""
        for c in data.get("choices") or []:
            reply += (c.get("message") or {}).get("content") or ""
        if reply.strip():
            _log(True, "OK", f"配置连通测试通过：{host} / {model}", 200)
            return True, reply.strip()[:80]
        _log(False, "EMPTY", "接口连通但模型返回空内容，请检查模型名", 200)
        return False, "接口连通但模型返回空内容，请检查模型名"
    except urllib.error.HTTPError as e:
        detail = redact(e.read().decode("utf-8", "replace")[:300]).replace(key, "[REDACTED]")
        msg = f"验证失败（HTTP {e.code}）：{detail}"
        _log(False, f"HTTP_{e.code}", msg, e.code)
        return False, msg
    except Exception as e:
        msg = "验证失败：" + redact(str(e)[:300]).replace(key, "[REDACTED]")
        _log(False, "NETWORK_ERROR", msg)
        return False, msg


def call_openai_api_messages(agent, messages):
    """OpenAI 兼容适配器：支持多轮 tool-use 对话 + 每 Agent 单独模型/线路。"""
    cfg = effective_api_config(agent["id"])
    key = cfg["key"]
    if not key:
        return 1, "", "尚未配置 API Key，请打开「一键配置」页面填写"
    body = json.dumps({
        "model": cfg["model"],
        "messages": messages,
        "temperature": 0.3,
    }).encode("utf-8")
    req = Request(cfg["base"] + "/chat/completions", data=body, headers={
        "Authorization": "Bearer " + key,
        "Content-Type": "application/json",
    }, method="POST")
    host = urlparse(cfg["base"]).netloc
    t0 = time.perf_counter()
    try:
        with urlopen(req, timeout=TIMEOUT) as f:
            data = json.loads(f.read().decode("utf-8", "replace"))
        text = ""
        for c in data.get("choices") or []:
            msg = c.get("message") or {}
            text += msg.get("content") or ""
        usage = data.get("usage") or {}
        metrics = {k: usage.get(k) for k in ("prompt_tokens", "completion_tokens", "total_tokens") if usage.get(k) is not None}
        dur = int((time.perf_counter() - t0) * 1000)
        ok = bool(text.strip())
        ai_log("INFO" if ok else "ERROR", "API_CALL", agent=agent["id"],
               result="OK" if ok else "EMPTY",
               summary=f"调用 {host} / {cfg['model']} 完成" if ok else "模型返回空内容",
               duration_ms=dur, metrics=metrics,
               context={"host": host, "model": cfg["model"], "http_status": 200, "key_present": True})
        return (0, text.strip(), "") if ok else (1, "", "模型返回空内容")
    except urllib.error.HTTPError as e:
        detail = redact(e.read().decode("utf-8", "replace")[:400])
        dur = int((time.perf_counter() - t0) * 1000)
        if e.code == 429:
            note_rate_limit(agent["id"], e.headers.get("Retry-After"), "api")
        ai_log("ERROR", "API_CALL", agent=agent["id"], result=f"HTTP_{e.code}",
               summary=detail, duration_ms=dur,
               context={"host": host, "model": cfg["model"], "http_status": e.code, "key_present": True})
        return 1, "", f"API HTTP {e.code}：{detail}"
    except Exception as e:
        detail = redact(str(e)[:300])
        dur = int((time.perf_counter() - t0) * 1000)
        ai_log("ERROR", "API_CALL", agent=agent["id"], result="NETWORK_ERROR",
               summary=detail, duration_ms=dur,
               context={"host": host, "model": cfg["model"], "key_present": True})
        return 1, "", f"API 调用失败：{detail}"


def call_openai_api(agent, prompt):
    """单轮调用（审核 / 拆解复用），保持原有接口不变。"""
    return call_openai_api_messages(agent, [
        {"role": "system", "content": agent.get("api_system", "你是一个靠谱的 AI 执行代理。")},
        {"role": "user", "content": prompt[:12000]},
    ])


def run_agent(agent, prompt, cwd, out_file=None):
    """统一适配器：返回 (exit_code, stdout, stderr)。后端只认内存 CFG（切换时已同步更新）。"""
    backend = CFG.get("backend", "api")
    if not agent.get("cmd_prefix") and backend != "api":
        return 1, "", "%s 未配置 CLI 命令，仅在 API 通道可用" % agent.get("name", "该 Agent")
    if backend == "api":
        return call_openai_api(agent, prompt)
    if agent.get("prompt_via") != "stdin_arg" and len(prompt) > 4000:
        ai_log("WARN", "CLI_PROMPT_TRUNCATED", None, agent=agent["id"], role="executor",
               result="TRUNCATED", summary="CLI 传参截断到 4000 字",
               context={"original_chars": len(prompt), "kept_chars": 4000})
    cmd = build_cmd(agent, prompt, out_file)
    kwargs = {
        "shell": True,
        "cwd": str(cwd),
        "capture_output": True,
        "text": True,
        "encoding": "utf-8",
        "errors": "replace",
        "timeout": TIMEOUT,
        "creationflags": getattr(subprocess, "CREATE_NO_WINDOW", 0),
    }
    if agent.get("prompt_via") == "stdin_arg":
        kwargs["input"] = prompt
    else:
        kwargs["stdin"] = subprocess.DEVNULL
    p = subprocess.run(cmd, **kwargs)
    if p.returncode != 0 and RATE_LIMIT_RE.search(p.stderr or ""):
        note_rate_limit(agent["id"], source="cli")
    text = ""
    if out_file and Path(out_file).exists():
        text = Path(out_file).read_text(encoding="utf-8", errors="replace").strip()
    if not text:
        text = (p.stdout or "").strip()
    return p.returncode, text, (p.stderr or "").strip()


# ---------- 工具层：结构化指令 → 本地/联网真实执行 → 成果落盘 ----------

class _TextParser(HTMLParser):
    """标准库 HTML 正文提取，保持零依赖。"""
    def __init__(self):
        super().__init__()
        self.parts = []
        self.skip = 0

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "noscript"):
            self.skip += 1
        if tag in ("p", "div", "br", "li", "h1", "h2", "h3", "h4", "tr", "section", "article"):
            self.parts.append("\n")

    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript") and self.skip:
            self.skip -= 1

    def handle_data(self, data):
        if not self.skip:
            self.parts.append(data)


def _html_text(html):
    p = _TextParser()
    try:
        p.feed(html)
    except Exception:
        return re.sub(r"<[^>]+>", " ", html)
    return p.parts and "".join(p.parts) or ""


def _public_ip_ok(host):
    """解析域名得到的所有 IP 都必须是公网地址，挡住 DNS rebinding 到内网。"""
    try:
        infos = socket.getaddrinfo(host, None)
    except Exception:
        return False, "域名无法解析"
    if not infos:
        return False, "域名无解析结果"
    for info in infos:
        try:
            ip = ipaddress.ip_address(str(info[4][0]).split("%")[0])
        except ValueError:
            continue
        if (ip.is_private or ip.is_loopback or ip.is_link_local or
                ip.is_reserved or ip.is_multicast or ip.is_unspecified):
            return False, "解析到内网/保留地址 %s" % ip
    return True, ""


def _safe_url(url):
    u = urlparse(str(url or "").strip())
    if u.scheme not in ("http", "https") or not u.hostname:
        return None, "仅支持 http/https 公开地址"
    h = u.hostname.lower()
    if _PRIVATE_HOST.match(h) or h.endswith((".local", ".internal", ".localdomain")):
        return None, "禁止访问内网/本机地址"
    if u.username or u.password:
        return None, "地址不得含凭据"
    ok, why = _public_ip_ok(h)
    if not ok:
        return None, "禁止访问内网/本机地址（%s）" % why
    return u.geturl(), ""


class _SafeRedirect(urllib.request.HTTPRedirectHandler):
    """每一跳重定向都重新做主机名 + 解析 IP 校验，防止 302 跳进内网。"""
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        u, e = _safe_url(newurl)
        if e:
            raise urllib.error.HTTPError(newurl, code, "重定向被拦截：" + e, headers, fp)
        return super().redirect_request(req, fp, code, msg, headers, u)


def _artifact_path(rel, must_exist=False, binary=False):
    """把相对路径锁死在 output/ 或 shared/ 内，返回 (Path|None, err)。
    shared/ 是全 Agent 共享资料区，output/ 是任务交付区，两者都走同一套读写工具。
    binary=True 时允许登记类二进制后缀；写入工具一律不给，避免用文本冒充图片。"""
    rel = str(rel or "").strip().replace("\\", "/")
    parts = rel.split("/")
    if (not rel or rel.startswith("/") or ".." in parts or ":" in rel
            or any(not p or p.startswith(".") for p in parts)):
        return None, "路径必须是 output/ 或 shared/ 下的相对路径"
    if parts[0] in ("shared", "output", "attachments"):
        root = {"shared": SHARED_ROOT, "output": OUTPUT_ROOT,
                "attachments": ATTACH_ROOT}[parts[0]].resolve()
        inner = "/".join(parts[1:])
    else:
        root, inner = OUTPUT_ROOT.resolve(), rel   # 不带前缀，兼容原有 output/ 写法
    if not inner:
        return None, "缺少文件名"
    p = (root / inner).resolve()
    try:
        p.relative_to(root)
    except ValueError:
        return None, "路径越界"
    allowed = (ARTIFACT_EXT | BINARY_ARTIFACT_EXT) if binary else ARTIFACT_EXT
    if p.suffix.lower() not in allowed:
        return None, "不支持的后缀：" + p.suffix
    if must_exist and not p.is_file():
        return None, "文件不存在：" + rel
    return p, ""


def _artifact_label(p):
    """路径 → 带根前缀的展示路径。"""
    rp = p.resolve()
    for root, prefix in ((SHARED_ROOT.resolve(), "shared"), (OUTPUT_ROOT.resolve(), "output"),
                         (ATTACH_ROOT.resolve(), "attachments")):
        try:
            return "%s/%s" % (prefix, rp.relative_to(root).as_posix())
        except ValueError:
            pass
    return rp.name


def _is_shared(p):
    try:
        p.resolve().relative_to(SHARED_ROOT.resolve())
        return True
    except ValueError:
        return False


# ---------- 任务级 git worktree 隔离（借鉴 Orca：代码类任务各改各的） ----------

def _git(args, cwd=None):
    """git 一律参数数组调用，绝不 shell=True 拼串。"""
    try:
        p = subprocess.run(["git"] + [str(x) for x in args], cwd=str(cwd or BASE),
                           capture_output=True, text=True, encoding="utf-8", errors="replace",
                           timeout=WORKTREE_TIMEOUT,
                           creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
        return p.returncode, (p.stdout or "").strip(), (p.stderr or "").strip()
    except Exception as e:
        return 1, "", redact(str(e)[:300])


def git_repo():
    rc, out, _ = _git(["rev-parse", "--is-inside-work-tree"], BASE)
    return rc == 0 and out == "true"


def worktree_name(tid, suffix=""):
    n = re.sub(r"[^A-Za-z0-9_-]", "", str(tid))[:64] or uuid.uuid4().hex[:8]
    return n + (("-" + re.sub(r"[^a-z0-9]", "", str(suffix).lower())) if suffix else "")


def worktree_paths(tid, suffix=""):
    """路径锁死在 worktree_root 内；返回 (dir, branch)。"""
    name = worktree_name(tid, suffix)
    d = (WORKTREE_ROOT / name).resolve()
    try:
        d.relative_to(WORKTREE_ROOT)
    except ValueError:
        return None, ""
    return d, "wb/" + name


def worktree_create(tid, suffix=""):
    """git worktree add <dir> -b <branch> <base_ref>；已存在时只在分支匹配才复用。"""
    d, br = worktree_paths(tid, suffix)
    if not d:
        return False, None, "", "worktree 路径越界"
    if d.exists():
        rc, cur, err = _git(["-C", str(d), "rev-parse", "--abbrev-ref", "HEAD"])
        return (rc == 0 and cur == br), d, br, (
            "" if (rc == 0 and cur == br) else ("目录已存在但分支不符（%s）" % (cur or err or "未知")))
    WORKTREE_ROOT.mkdir(parents=True, exist_ok=True)
    rc, out, err = _git(["worktree", "add", str(d), "-b", br, WORKTREE_BASE_REF], BASE)
    if rc != 0:
        return False, d, br, (err or out or "git worktree add 失败")[:500]
    return True, d, br, ""


def task_worktree(t, slot=None):
    """取执行槽的 worktree/branch/diff_stat；竞速槽各自一份，普通任务用顶层字段。"""
    if slot:
        for s in (t.get("race_slots") or []):
            if s.get("slot") == slot:
                return s.get("worktree", ""), s.get("branch", ""), s.get("diff_stat", "")
        return "", "", ""
    return t.get("worktree", ""), t.get("branch", ""), t.get("diff_stat", "")


def worktree_assign_fields(t, suffix=""):
    """派单前准备：返回 (写入 STATE_CHANGED 的字段, 错误)。非 code / 开关关 → 空字段。"""
    if not WORKTREE_ENABLED or t.get("kind") != "code":
        return {}, ""
    old = "" if suffix else (t.get("worktree") or "")
    if old and Path(old).is_dir():
        return {}, ""                      # 返工 / 重启复用同一 worktree
    if old and not Path(old).is_dir():
        return {}, "worktree 目录已不存在（%s），不静默重建，需人工处理" % old
    if not git_repo():
        return {}, "当前目录不是 git 仓库，code 任务降级为普通 output/ 流程"
    ok, d, br, err = worktree_create(t["id"], suffix)
    if not ok:
        return {}, err
    return {"worktree": str(d), "branch": br}, ""


def worktree_diff(wt):
    """只读收集：status --porcelain + diff --stat + 完整 diff（含新文件正文）。"""
    if not wt or not Path(wt).is_dir():
        return "", ""
    _, st, _ = _git(["-C", str(wt), "status", "--porcelain", "--untracked-files=all"])
    _, ds, _ = _git(["-C", str(wt), "diff", "--stat"])
    _, full, _ = _git(["-C", str(wt), "diff", "--no-color"])
    stat = ("[状态]\n" + st + "\n[diff --stat]\n" + ds).strip()
    for line in st.splitlines():
        if line.startswith("?? "):
            p = Path(wt) / line[3:].strip().strip('"')
            try:
                if p.is_file() and p.stat().st_size < 200000:
                    full += "\n--- 新文件 %s ---\n%s" % (
                        line[3:].strip(), p.read_text(encoding="utf-8", errors="replace")[:20000])
            except OSError:
                pass
    return stat[:4000], full[:200000]


def worktree_diff_artifact(t, full, suffix=""):
    """完整 diff 落盘 output/<brief_id>/<task_id>.diff，走成果白名单。"""
    rel = "%s/%s.diff" % (t.get("brief_id") or "standalone", worktree_name(t["id"], suffix))
    ok, _ = tool_write_artifact({"path": rel, "content": clip_utf8(full, ARTIFACT_MAX - 64) or "（无 diff）"})
    return "output/" + rel if ok else ""


def worktree_write(wt, rel, content):
    """工具层写文件重定向到该任务 worktree；路径锁死，绝不写主工作区。"""
    rel = str(rel or "").strip().replace("\\", "/")
    parts = rel.split("/")
    if (not rel or rel.startswith("/") or ".." in parts or ":" in rel
            or any(not p or p.startswith(".") for p in parts)):
        return False, "路径必须是 worktree 内的相对路径"
    root = Path(wt).resolve()
    p = (root / "/".join(parts)).resolve()
    try:
        p.relative_to(root)
    except ValueError:
        return False, "路径越界"
    if p.suffix.lower() not in CODE_EXT:
        return False, "不支持的文件后缀：" + p.suffix
    if len(str(content).encode("utf-8")) > ARTIFACT_MAX:
        return False, "内容超过 512KB 上限"
    if not str(content).strip():
        return False, "content 为空"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(str(content), encoding="utf-8")
    return True, "worktree 文件：worktrees/%s/%s（%d 字节）" % (root.name, rel, p.stat().st_size)


def worktree_review_block(task, slot=None):
    """审核 prompt 附分支 / diff_stat / diff 前 6000 字与范围检查标准。"""
    if not WORKTREE_ENABLED or task.get("kind") != "code":
        return ""
    wt, br, stat = task_worktree(task, slot)
    if not wt:
        return ""
    suffix = str(slot).lower() if slot else ""
    rel = "%s/%s.diff" % (task.get("brief_id") or "standalone", worktree_name(task["id"], suffix))
    p, _ = _artifact_path(rel, must_exist=True)
    full = p.read_text(encoding="utf-8", errors="replace")[:6000] if p else ""
    return ("\n【代码改动·worktree 隔离】分支 %s\n%s\n【完整 diff 前 6000 字】\n%s\n"
            "补充判定标准：改动是否只涉及任务范围、有无无关文件；越界即 REJECT。\n"
            % (br, stat[:2000], full))


def worktree_commit(wt, tid):
    """人工合并前把 worktree 工作区改动提交到该分支；commit 不是 merge，仍由先生决定合并。"""
    if not wt or not Path(wt).is_dir():
        return False, "worktree 目录不存在"
    _, st, _ = _git(["-C", str(wt), "status", "--porcelain"])
    if not st:
        return False, "无新改动"
    _git(["-C", str(wt), "add", "-A"])
    rc, out, err = _git(["-C", str(wt), "-c", "user.name=agent-workbench",
                         "-c", "user.email=workbench@local", "commit", "-m",
                         "workbench: %s" % tid])
    return rc == 0, (out or err or "")[:300]


def worktree_clean(t, tid, branches, dirs, reason="人工清理"):
    """git worktree remove --force + git branch -D；逐项记录结果。"""
    res = []
    for d in dirs:
        rc, _, err = _git(["worktree", "remove", "--force", str(d)], BASE)
        res.append({"dir": str(d), "ok": rc == 0, "error": err[:300]})
    for br in branches:
        rc, _, err = _git(["branch", "-D", br], BASE)
        res.append({"branch": br, "ok": rc == 0, "error": err[:300]})
    ok = all(x["ok"] for x in res)
    log_event("WORKTREE_CLEANED", tid, {"result": "OK" if ok else "PARTIAL",
                                        "by": "human", "reason": reason, "branches": branches, "items": res})
    return {"ok": ok, "items": res}


def worktree_human_action(tid, action):
    """只能由先生在看板触发；绝不自动 merge、绝不强行解决冲突。"""
    t = TASKS.get(tid)
    if not t:
        return {"error": "task not found"}
    if t.get("status") != "DONE":
        return {"error": "仅已完成（DONE）任务可合并 / 清理 worktree"}
    wt, br, _ = task_worktree(t)
    branches = ([s.get("branch") for s in (t.get("race_slots") or []) if s.get("branch")]
                if t.get("race_slots") else ([br] if br else []))
    dirs = ([s.get("worktree") for s in (t.get("race_slots") or []) if s.get("worktree")]
            if t.get("race_slots") else ([wt] if wt else []))
    if not branches:
        return {"error": "该任务没有 worktree 分支"}
    if action == "merge":
        committed, cmsg = worktree_commit(wt or (dirs[0] if dirs else ""), tid)
        rc, out, err = _git(["merge", "--no-edit", br or branches[0]], BASE)
        if rc != 0:
            _git(["merge", "--abort"], BASE)
            log_event("WORKTREE_MERGED", tid, {"result": "CONFLICT", "branch": br,
                                               "error": (err or out)[:500], "by": "human",
                                               "committed": committed})
            return {"error": "合并冲突，已回滚并停在人工闸门：" + (err or out)[:300]}
        log_event("WORKTREE_MERGED", tid, {"result": "OK", "branch": br, "by": "human",
                                           "stat": out[:500], "committed": committed,
                                           "commit": cmsg[:200]})
        r = {"ok": True, "branch": br, "stat": out[:500]}
        if not WORKTREE_KEEP:
            r["cleaned"] = worktree_clean(t, tid, branches, dirs, "合并后自动清理（worktree_keep_on_done=false）")
        return r
    if action == "clean":
        return worktree_clean(t, tid, branches, dirs)
    return {"error": "action must be merge or clean"}


# ---------- 同题竞速（借鉴 Orca：重要任务双跑比选，token 换质量） ----------

def race_slot(t, slot):
    return next((s for s in (t.get("race_slots") or []) if s.get("slot") == slot), None)


def race_slots_copy(t):
    return [dict(s) for s in (t.get("race_slots") or [])]


def race_reviewer(t, reserved=None):
    """第三个 Agent 做对比审核：沿审核环找下一位不在两个执行槽里的就绪者。"""
    pool = [a for a in ready_ids() if not (reserved and reserved.get(a) is not None)]
    exs = {s.get("executor") for s in (t.get("race_slots") or [])}
    cur = (t.get("race_slots") or [{}])[0].get("executor")
    seen = set()
    for _ in range(len(RING) + 1):
        cur = RING.get(cur)
        if not cur or cur in seen:
            break
        seen.add(cur)
        if cur in pool and cur not in exs:
            return cur
    return next((a for a in pool if a not in exs), None)


def race_loser_artifact(t, loser):
    """败者产出归档备查：output/<brief_id>/<task_id>_race_loser_R<轮>.md。"""
    rel = "%s/%s_race_loser_R%d.md" % (t.get("brief_id") or "standalone",
                                       worktree_name(t["id"]), t.get("round", 1))
    ok, _ = tool_write_artifact({"path": rel,
                                 "content": clip_utf8(loser.get("output") or "（败者槽无产出）", ARTIFACT_MAX - 64)})
    return "output/" + rel if ok else ""


def race_review_prompt(task, reviewer_id):
    """对比式审核：A/B 各截断 6000 字，输出带 winner 的 JSON。"""
    rv = AGENT_MAP[reviewer_id]["name"]
    slots = task.get("race_slots") or []
    a, b = race_slot(task, "A") or {}, race_slot(task, "B") or {}
    nm = lambda aid: AGENT_MAP.get(aid, {}).get("name", aid or "-")
    return (
        f"你是审核官 {rv}，对比两位 Agent 独立完成同一任务的两份产出，选出胜者。不要自己动手改文件。\n\n"
        f"【任务标题】{task['title']}\n"
        f"【任务要求】{task['description'] or task['title']}{notes_block(task)}\n"
        f"【执行轮次】第 {task['round']} 轮\n"
        f"【A 槽 · {nm(a.get('executor'))}】\n{(a.get('output') or '（无产出）')[:6000]}\n"
        + worktree_review_block(task, "A")
        + f"【B 槽 · {nm(b.get('executor'))}】\n{(b.get('output') or '（无产出）')[:6000]}\n"
        + worktree_review_block(task, "B")
        + shared_context_block(task) + "\n"
        + "请严格只输出一个 JSON 对象，不要 Markdown 代码块、不要其他文字：\n"
        '{"verdict":"PASS或REJECT","winner":"A或B","score_a":0到100的整数,"score_b":0到100的整数,'
        '"issues":["具体问题列表"],"summary":"为什么选胜者、为什么不选另一份"}\n'
        "判定标准：是否真正完成任务、有无明显错误或遗漏、产出是否可交付、是否复用了共享资料、"
        "代码改动是否只涉及任务范围；两份都不合格就 REJECT 但仍要给出 winner（返工只重跑胜者槽）。"
    )


# ---------- 需求附件：文件（含图片）落盘 / 链接校验 / 上下文注入 ----------

def _attach_name(name):
    """净化附件文件名，返回 (安全 basename, err)。含路径/.. 的原始名直接拒绝，不静默改名。"""
    raw = str(name or "").strip()
    if ".." in raw or "/" in raw or "\\" in raw or ":" in raw:
        return "", "附件名不得含路径或 .."
    s = raw
    if not s or s.startswith("."):
        return "", "附件文件名不合法"
    s = re.sub(r"[^0-9A-Za-z\u4e00-\u9fff._\- ]+", "_", s)[:120]
    if not s or s.startswith(".") or Path(s).suffix.lower() not in ATTACH_EXT:
        return "", "不支持的附件类型：" + (Path(s).suffix or "无后缀")
    return s, ""


def _attach_path(rel, must_exist=False):
    """把相对路径锁死在 attachments/ 内，返回 (Path|None, err)。"""
    rel = str(rel or "").strip().replace("\\", "/")
    parts = rel.split("/")
    if (not rel or rel.startswith("/") or ".." in parts or ":" in rel
            or any(not p or p.startswith(".") for p in parts)):
        return None, "附件路径不合法"
    root = ATTACH_ROOT.resolve()
    p = (root / rel).resolve()
    try:
        p.relative_to(root)
    except ValueError:
        return None, "附件路径越界"
    if p.suffix.lower() not in ATTACH_EXT:
        return None, "不支持的附件类型"
    if must_exist and not p.is_file():
        return None, "附件不存在"
    return p, ""


def save_brief_attachments(bid, items):
    """base64 附件落盘到 attachments/<需求号>/；返回 (清单, err)。"""
    if not items:
        return [], ""
    if not isinstance(items, list):
        return [], "attachments 必须是数组"
    if len(items) > ATTACH_MAX_FILES:
        return [], "单次最多 %d 个附件" % ATTACH_MAX_FILES
    staged = []
    for it in items:
        if not isinstance(it, dict):
            return [], "附件项格式错误"
        name, e = _attach_name(it.get("name"))
        if e:
            return [], e
        raw = str(it.get("content") or "")
        if raw.startswith("data:") and "," in raw[:120]:
            raw = raw.split(",", 1)[1]
        try:
            data = base64.b64decode(raw, validate=True)
        except Exception:
            return [], "附件 %s 不是合法的 base64" % name
        if not data:
            return [], "附件 %s 内容为空" % name
        if len(data) > ATTACH_MAX:
            return [], "附件 %s 超过 8MB 上限" % name
        staged.append((name, data))
    root = ATTACH_ROOT.resolve() / bid
    rows = []
    for name, data in staged:
        p = root / name
        if p.exists():
            stem, suf = Path(name).stem, Path(name).suffix
            p = root / ("%s_%s%s" % (stem, uuid.uuid4().hex[:4], suf))
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_bytes(data)
        rel = p.relative_to(ATTACH_ROOT.resolve()).as_posix()
        ext = p.suffix.lower()
        rows.append({"name": p.name, "path": "attachments/" + rel,
                     "url": "/attachments/" + quote(rel), "size": len(data), "ext": ext,
                     "kind": "image" if ext in ATTACH_IMG_EXT else
                             ("text" if ext in ARTIFACT_EXT else "doc"),
                     "brief_id": bid})
    return rows, ""


def normalize_links(links):
    """校验链接：仅 http/https 公开地址，禁内网与凭据，去重，上限 10 条。"""
    if not links:
        return [], ""
    if isinstance(links, str):
        links = [x.strip() for x in re.split(r"[\s,;]+", links) if x.strip()]
    if not isinstance(links, list):
        return [], "links 必须是数组"
    if len(links) > 10:
        return [], "最多 10 条链接"
    out = []
    for u in links:
        safe, e = _safe_url(u)
        if e:
            return [], "链接不合法：%s（%s）" % (str(u)[:80], e)
        if safe not in out:
            out.append(safe)
    return out, ""


def _list_attachments_uncached():
    root = ATTACH_ROOT.resolve()
    rows = []
    if not root.exists():
        return rows
    for p in sorted(root.rglob("*"), key=lambda x: x.stat().st_mtime, reverse=True):
        if p.is_file() and p.suffix.lower() in ATTACH_EXT:
            rel = p.relative_to(root).as_posix()
            ext = p.suffix.lower()
            rows.append({"name": p.name, "path": "attachments/" + rel,
                         "url": "/attachments/" + quote(rel), "size": p.stat().st_size, "ext": ext,
                         "kind": "image" if ext in ATTACH_IMG_EXT else
                                 ("text" if ext in ARTIFACT_EXT else "doc"),
                         "brief_id": rel.split("/")[0] if "/" in rel else ""})
    return rows


def list_attachments():
    return _cached(_LIST_CACHE, _LIST_LOCK, "attachments", LIST_CACHE_TTL, _list_attachments_uncached)


def brief_assets_block(bid):
    """本需求附件与链接索引，注入拆解/执行/审核上下文。"""
    b = BRIEFS.get(bid) or {}
    att, links = b.get("attachments") or [], b.get("links") or []
    if not att and not links:
        return ""
    L = ["\n\n## 本需求附件与链接（先生提交需求时一并给出）"]
    if att:
        L.append("附件 %d 份（文本类可用 read_artifact 传 attachments/ 前缀读正文）：" % len(att))
        for a in att[:10]:
            L.append("- %s · %.1fKB · %s · %s" % (
                a.get("path", ""), a.get("size", 0) / 1024,
                {"image": "图片", "text": "文本", "doc": "文档"}.get(a.get("kind"), "文档"),
                a.get("url", "")))
        L.append("图片/文档类只给路径与元信息，模型不能直读图像内容；需要正文请用文本类附件或用 web_fetch 打开链接。")
    if links:
        L.append("参考链接 %d 条（用 web_fetch 打开取正文）：" % len(links))
        for u in links[:10]:
            L.append("- " + u)
    return "\n".join(L)


def tool_web_fetch(args):
    """只读 GET 公开网页/API，禁止内网与凭据外带。"""
    url, e = _safe_url(args.get("url"))
    if e:
        return False, e
    req = Request(url, headers={
        "User-Agent": "Mozilla/5.0 (compatible; AgentWorkbench/1.0)",
        "Accept": "text/html,application/json,text/plain,*/*",
    })
    try:
        with urllib.request.build_opener(_SafeRedirect()).open(req, timeout=WEB_TIMEOUT) as f:
            ctype = (f.headers.get("Content-Type") or "").lower()
            raw = f.read(1500000)
            final = f.geturl()
            _, e = _safe_url(final)   # 最终落地地址再兜一次
            if e:
                return False, "最终地址被拦截：" + e
        enc = "utf-8"
        m = re.search(r"charset=([\w-]+)", ctype)
        if m:
            enc = m.group(1)
        text = raw.decode(enc, errors="replace")
        if "html" in ctype or text.lstrip()[:200].lower().startswith(("<!doctype", "<html")):
            text = _html_text(text)
        text = re.sub(r"\n{3,}", "\n\n", text).strip()
        if len(text) > WEB_MAX:
            text = text[:WEB_MAX] + "\n…[截断]"
        return True, f"[{final}]\n{text}" if text else "[%s] 页面无可读正文" % final
    except Exception as ex:
        return False, "抓取失败：" + redact(str(ex)[:240])


def tool_web_search(args):
    """联网检索：github 引擎走官方 API（稳定、无需 Key），ddg 为通用网页检索。"""
    q = str(args.get("query", "")).strip()
    if not q:
        return False, "缺少 query"
    engine = str(args.get("engine", "ddg")).lower()
    if engine == "github":
        url = "https://api.github.com/search/repositories?q=" + quote(q) + "&sort=stars&order=desc&per_page=8"
        u, e = _safe_url(url)
        if e:
            return False, e
        try:
            req = Request(u, headers={"User-Agent": "AgentWorkbench/1.0",
                                      "Accept": "application/vnd.github+json"})
            with urlopen(req, timeout=WEB_TIMEOUT) as f:
                data = json.loads(f.read().decode("utf-8", "replace"))
            items = data.get("items") or []
            lines = [f"GitHub 检索「{q}」共 {data.get('total_count', 0)} 条，Top {len(items)}："]
            lines += [f"{i+1}. {x.get('full_name')} ★{x.get('stargazers_count')} | "
                      f"{(x.get('description') or '')[:140]} | {x.get('html_url')}"
                      for i, x in enumerate(items)]
            return True, "\n".join(lines)[:WEB_MAX]
        except urllib.error.HTTPError as ex:
            if ex.code == 403:
                # 未认证 API 被共享出口限流时，自动降级到公开网页检索
                ok2, body2 = _ddg("site:github.com " + q)
                if ok2:
                    return True, "GitHub API 限流（403），已降级网页检索：\n" + body2[:WEB_MAX]
            return False, "GitHub 检索失败 HTTP %d：%s" % (ex.code, redact(str(ex)[:160]))
        except Exception as ex:
            return False, "GitHub 检索失败：" + redact(str(ex)[:240])
    return _ddg(q)


def _ddg(q):
    ok, text = tool_web_fetch({"url": "https://html.duckduckgo.com/html/?q=" + quote(q)})
    if not ok:
        return False, text
    body = text.split("\n", 1)[1] if text.startswith("[http") and "\n" in text else text
    return True, ("检索「%s」：\n%s" % (q, body[:WEB_MAX]))


def tool_write_artifact(args):
    """把成果/共享资料写成文件，路径锁在 output/ 或 shared/ 内，仅白名单后缀。"""
    if str(args.get("path") or "").strip().replace("\\", "/").startswith("attachments/"):
        return False, "attachments/ 是先生附件的只读区，交付成果请写 output/ 或 shared/"
    p, e = _artifact_path(args.get("path"))
    if e:
        return False, e
    content = str(args.get("content", ""))
    if not content.strip():
        return False, "content 为空"
    if len(content.encode("utf-8")) > ARTIFACT_MAX:
        return False, "内容超过 512KB 上限"
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_text(content, encoding="utf-8")
    label = _artifact_label(p)
    zone = "共享资料（全体 Agent 可见）" if _is_shared(p) else "交付成果"
    return True, "%s：%s（%d 字节）" % (zone, label, p.stat().st_size)


def tool_register_artifact(args):
    """把本机已生成的图片 / 3D / 视频等二进制产物登记进成果区：复制副本，绝不动原文件。
    只信本机真实存在的文件，校验后缀与大小；目标路径仍由 _artifact_path 锁在 output/ 内。"""
    raw = str(args.get("path") or "").strip()
    if not raw:
        return False, "path 为空（给渲染产物的绝对路径，或工作台根目录下的相对路径）"
    src = Path(raw).expanduser()
    if not src.is_absolute():
        src = BASE / src
    try:
        src = src.resolve()
    except Exception:
        return False, "路径无法解析"
    if not src.is_file():
        return False, "文件不存在或不是普通文件：" + redact(str(src)[:160])
    ext = src.suffix.lower()
    if ext not in BINARY_ARTIFACT_EXT:
        return False, "不支持登记的后缀 %s（可登记：%s）" % (ext, ", ".join(sorted(BINARY_ARTIFACT_EXT)))
    size = src.stat().st_size
    if size == 0:
        return False, "文件为空"
    if size > REGISTER_MAX:
        return False, "文件 %d MB 超过 %d MB 上限" % (size // (1024 * 1024), REGISTER_MAX // (1024 * 1024))
    tid = str(args.get("_tid") or "").strip() or "standalone"
    t = TASKS.get(tid) or {}
    folder = re.sub(r"[^A-Za-z0-9_-]", "", str(t.get("brief_id") or "standalone"))[:60] or "standalone"
    safe = re.sub(r"[^A-Za-z0-9._-]", "_", src.name)[:80]
    stem = "%s_R%d_%s" % (re.sub(r"[^A-Za-z0-9_-]", "", tid)[:40] or "render",
                          int(t.get("round") or 1), safe)
    base = stem[:-len(ext)] if stem.endswith(ext) else stem
    dst = OUTPUT_ROOT.resolve() / folder / stem
    n = 2
    while dst.exists():
        dst = OUTPUT_ROOT.resolve() / folder / ("%s_%d%s" % (base, n, ext))
        n += 1
    dst.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy2(src, dst)
    label = _artifact_label(dst)
    return True, "成果已登记：%s（%d 字节，来源 %s）" % (label, size, redact(str(src)[:160]))


def tool_read_artifact(args):
    p, e = _artifact_path(args.get("path"), must_exist=True)
    if e:
        return False, e
    text = p.read_text(encoding="utf-8", errors="replace")
    return True, ("%s：\n%s" % (_artifact_label(p), text[:WEB_MAX]))


def tool_list_artifacts(args=None):
    rows = []
    for root, prefix in ((SHARED_ROOT.resolve(), "shared"), (OUTPUT_ROOT.resolve(), "output")):
        if not root.exists():
            continue
        for p in sorted(root.rglob("*")):
            if p.is_file() and p.suffix.lower() in (ARTIFACT_EXT | BINARY_ARTIFACT_EXT):
                rows.append("%s/%s · %dB" % (prefix, p.relative_to(root).as_posix(), p.stat().st_size))
    return True, "\n".join(sorted(rows)[:100]) or "（暂无文件）"


# ---------- 能力层：各 Agent 自己安装的 skill 与 MCP 工具，由 Agent 自主决定调用 ----------

MCP_INIT = {"protocolVersion": "2024-11-05", "capabilities": {},
            "clientInfo": {"name": "AgentWorkbench", "version": "1.0"}}


def _cap_sources(agent_id):
    c = CAP_SOURCES.get(agent_id) or {}
    dirs = [Path(str(x)).expanduser() for x in (c.get("skill_dirs") or [])]
    mcp = Path(str(c["mcp_config"])).expanduser() if c.get("mcp_config") else None
    return dirs, mcp


def _parse_mcp_config(path):
    """WorkBuddy mcp.json / Codex config.toml → {name: 归一 cfg}。只读配置，不打印凭据值。"""
    out = {}
    if not path or not Path(path).is_file():
        return out
    try:
        text = Path(path).read_text(encoding="utf-8", errors="replace")
    except Exception:
        return out
    if str(path).lower().endswith(".toml"):
        try:
            import tomllib
            data = tomllib.loads(text)
        except Exception:
            return out
        for name, v in (data.get("mcp_servers") or {}).items():
            if isinstance(v, dict):
                out[name] = {"type": "stdio", "command": str(v.get("command") or ""),
                             "args": list(v.get("args") or []), "url": "",
                             "headers": {}, "env": dict(v.get("env") or {})}
    else:
        try:
            data = json.loads(text)
        except Exception:
            return out
        for name, v in (data.get("mcpServers") or {}).items():
            if isinstance(v, dict):
                out[name] = {"type": v.get("type") or ("streamableHttp" if v.get("url") else "stdio"),
                             "command": str(v.get("command") or ""), "args": list(v.get("args") or []),
                             "url": str(v.get("url") or ""), "headers": dict(v.get("headers") or {}),
                             "env": dict(v.get("env") or {})}
    return out


def agent_skills(agent_id):
    """该 Agent 自己安装的 skill（不读别人的 skill 目录），结果短期缓存。"""
    ck = ("skills", agent_id)
    with _CAP_LOCK:
        hit = _CAP_CACHE.get(ck)
        if hit and time.time() - hit[0] < CAP_CACHE_TTL:
            return hit[1]
    rows = _agent_skills_raw(agent_id)
    with _CAP_LOCK:
        _CAP_CACHE[ck] = (time.time(), rows)
    return rows


def _agent_skills_raw(agent_id):
    dirs, _ = _cap_sources(agent_id)
    rows = []
    for root in dirs:
        if not root.is_dir():
            continue
        for p in sorted(root.iterdir()):
            if not p.is_dir():
                continue
            sk = p / "SKILL.md"
            desc = ""
            if sk.is_file():
                try:
                    for line in sk.read_text(encoding="utf-8", errors="replace").splitlines()[:40]:
                        s = line.strip()
                        if s and not s.startswith(("---", "#", "name:", "description:", ">", "|", "```", "-")) and len(s) > 8:
                            desc = s[:80]
                            break
                except Exception:
                    pass
            rows.append({"name": p.name, "has_skill": sk.is_file(),
                         "has_scripts": (p / "scripts").is_dir(), "desc": desc,
                         "path": str(sk) if sk.is_file() else ""})
    return rows


def agent_mcp(agent_id):
    ck = ("mcp", agent_id)
    with _CAP_LOCK:
        hit = _CAP_CACHE.get(ck)
        if hit and time.time() - hit[0] < CAP_CACHE_TTL:
            return hit[1]
    _, cfg = _cap_sources(agent_id)
    val = _parse_mcp_config(cfg)
    with _CAP_LOCK:
        _CAP_CACHE[ck] = (time.time(), val)
    return val


def _mcp_result_text(res):
    if not isinstance(res, dict):
        return str(res)[:WEB_MAX]
    c = res.get("content")
    if isinstance(c, list):
        parts = [str(x.get("text", "")) if isinstance(x, dict) and x.get("type") == "text"
                 else json.dumps(x, ensure_ascii=False)[:1000] for x in c]
        return ("\n".join(parts) or json.dumps(res, ensure_ascii=False))[:WEB_MAX]
    return json.dumps(res, ensure_ascii=False)[:WEB_MAX]


def _mcp_stdio(server, steps):
    """一进程内完成 initialize → initialized → 目标调用，避免会话状态丢失。

    stdout 由独立线程读进队列，主线程用 queue.get(timeout=剩余时间) 等待，
    这样 MCP server 完全不输出时 MCP_TIMEOUT 也能真正生效（readline 会永久阻塞）。
    """
    cmd = [str(server.get("command") or "")] + [str(x) for x in (server.get("args") or [])]
    if not cmd[0]:
        return [], "未配置 MCP command"
    env = os.environ.copy()
    env.update({str(k): str(v) for k, v in (server.get("env") or {}).items()})
    try:
        p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True, encoding="utf-8", errors="replace",
                             env=env, creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))
    except Exception as ex:
        return [], "启动 MCP 失败：" + redact(str(ex)[:200])
    q = queue.Queue()

    def _reader():
        try:
            for line in p.stdout:
                q.put(("line", line))
        except Exception as ex:
            q.put(("err", str(ex)))
        finally:
            q.put(("eof", ""))

    threading.Thread(target=_reader, daemon=True).start()
    results, err = [], ""
    try:
        for i, (method, params, notify) in enumerate(steps, 1):
            msg = {"jsonrpc": "2.0", "method": method, "params": params or {}}
            if not notify:
                msg["id"] = i
            try:
                p.stdin.write(json.dumps(msg, ensure_ascii=False) + "\n")
                p.stdin.flush()
            except Exception as ex:
                err = "MCP 写入失败：" + redact(str(ex)[:200])
                break
            if notify:
                continue
            deadline, got = time.time() + MCP_TIMEOUT, None
            while True:
                remain = deadline - time.time()
                if remain <= 0:
                    err = "MCP 超时（%ds）：%s" % (MCP_TIMEOUT, method)
                    break
                try:
                    kind, line = q.get(timeout=min(remain, 0.5))
                except queue.Empty:
                    continue
                if kind == "eof":
                    err = "MCP 进程提前退出：" + method
                    break
                if kind == "err":
                    err = "MCP 读取异常：" + redact(line[:200])
                    break
                line = line.strip()
                if not line:
                    continue
                try:
                    obj = json.loads(line)
                except Exception:
                    continue
                if obj.get("id") == i:
                    got = obj
                    break
            if err:
                break
            if got is None:
                err = "MCP 无响应：" + method
                break
            if "error" in got:
                err = "MCP 错误：" + str(got["error"])[:300]
                break
            results.append(got.get("result") or {})
    except Exception as ex:
        err = "MCP 通信异常：" + redact(str(ex)[:200])
    finally:
        try:
            p.stdin.close()
        except Exception:
            pass
        try:
            p.terminate()
        except Exception:
            pass
        try:
            p.wait(timeout=3)
        except Exception:
            try:
                p.kill()
            except Exception:
                pass
    return results, err


def _mcp_http(server, method, params, session_id=None, notify=False):
    """streamableHttp MCP：仅访问配置里声明的 URL，不走公开网页的 _safe_url 限制。"""
    url = str(server.get("url") or "")
    if not url.startswith(("http://", "https://")):
        return None, "", "未配置 MCP URL"
    msg = {"jsonrpc": "2.0", "method": method, "params": params or {}}
    if not notify:
        msg["id"] = 1
    headers = {"Content-Type": "application/json", "Accept": "application/json, text/event-stream"}
    headers.update({str(k): str(v) for k, v in (server.get("headers") or {}).items()})
    if session_id:
        headers["Mcp-Session-Id"] = session_id
    sid = session_id or ""
    try:
        req = Request(url, data=json.dumps(msg, ensure_ascii=False).encode("utf-8"),
                      headers=headers, method="POST")
        with urlopen(req, timeout=MCP_TIMEOUT) as f:
            raw = f.read(600000).decode("utf-8", "replace")
            sid = f.headers.get("Mcp-Session-Id") or sid
            ctype = (f.headers.get("Content-Type") or "").lower()
    except Exception as ex:
        return None, sid, "MCP HTTP 失败：" + redact(str(ex)[:200])
    if notify:
        return {}, sid, ""
    text = raw
    if "text/event-stream" in ctype or raw.lstrip().startswith(("event:", "data:")):
        for line in raw.splitlines():
            if line.startswith("data:"):
                text = line[5:].strip()
                break
    try:
        obj = json.loads(text)
    except Exception:
        return None, sid, "MCP 响应无法解析：" + text[:200]
    if "error" in obj:
        return None, sid, "MCP 错误：" + str(obj["error"])[:300]
    return obj.get("result") or {}, sid, ""


def mcp_invoke(agent_id, server_name, tool_name=None, arguments=None):
    servers = agent_mcp(agent_id)
    sv = servers.get(server_name)
    if not sv:
        return False, "本 Agent 未配置 MCP server：%s（可用：%s）" % (server_name, ", ".join(servers) or "无")
    if not sv.get("url"):
        steps = [("initialize", MCP_INIT, False), ("notifications/initialized", {}, True)]
        steps.append(("tools/call", {"name": tool_name, "arguments": arguments or {}}, False)
                     if tool_name else ("tools/list", {}, False))
        res, err = _mcp_stdio(sv, steps)
        if err:
            return False, err
        return True, (_mcp_result_text(res[-1]) if tool_name
                      else json.dumps(res[-1], ensure_ascii=False)[:WEB_MAX])
    r, sid, err = _mcp_http(sv, "initialize", MCP_INIT)
    if err:
        return False, err
    _mcp_http(sv, "notifications/initialized", {}, sid, notify=True)
    method = "tools/call" if tool_name else "tools/list"
    params = {"name": tool_name, "arguments": arguments or {}} if tool_name else {}
    r, sid, err = _mcp_http(sv, method, params, sid)
    if err:
        return False, err
    return True, (_mcp_result_text(r) if tool_name else json.dumps(r, ensure_ascii=False)[:WEB_MAX])


def tool_list_capabilities(args=None):
    aid = str((args or {}).get("_agent") or "")
    if aid not in AGENT_MAP:
        return False, "缺少 Agent 身份"
    sk, mc = agent_skills(aid), agent_mcp(aid)
    # MCP 块前置：skill 多的 Agent 也不能把 MCP 清单挤出截断窗口
    L = ["本 Agent 自有能力（用不用、怎么用由你自主决定）：",
         "MCP server %d 个（mcp_call 传 server 名；tool_name 留空即列工具）：" % len(mc)]
    for n, v in mc.items():
        L.append("- %s · %s%s" % (n, v["type"], (" · " + v["url"][:80]) if v["url"] else ""))
    L.append("已装 skill %d 个（read_skill 传 skill 名读完整指令）：" % len(sk))
    for s in sk[:90]:
        L.append("- %s%s%s" % (s["name"], " · scripts" if s["has_scripts"] else "",
                               (" · " + s["desc"][:60]) if s["desc"] else ""))
    return True, "\n".join(L)[:WEB_MAX]


def tool_read_skill(args):
    aid = str(args.get("_agent") or "")
    name = str(args.get("skill", "")).strip()
    if not name:
        return False, "缺少 skill 名"
    for s in agent_skills(aid):
        if s["name"] == name and s["path"]:
            text = Path(s["path"]).read_text(encoding="utf-8", errors="replace")
            return True, "【skill %s 完整指令】\n%s" % (name, text[:SKILL_MAX])
    return False, "本 Agent 未装此 skill：%s（先用 list_capabilities 查清单）" % name


def tool_mcp_call(args):
    aid = str(args.get("_agent") or "")
    server = str(args.get("server", "")).strip()
    if not server:
        return False, "缺少 server 名（用 list_capabilities 查清单）"
    return mcp_invoke(aid, server, str(args.get("tool_name", "")).strip() or None,
                      args.get("arguments") if isinstance(args.get("arguments"), dict) else {})


CAP_TOOLS = ("list_capabilities", "read_skill", "mcp_call")

TOOL_FUNCS = {
    "list_capabilities": tool_list_capabilities,
    "read_skill": tool_read_skill,
    "mcp_call": tool_mcp_call,
    "web_fetch": tool_web_fetch,
    "web_search": tool_web_search,
    "write_artifact": tool_write_artifact,
    "register_artifact": tool_register_artifact,
    "read_artifact": tool_read_artifact,
    "list_artifacts": tool_list_artifacts,
}

TOOL_SPECS = [
    {"name": "list_capabilities", "desc": "列出本 Agent 自己安装的 skill 与 MCP server 全清单", "args": "{}"},
    {"name": "read_skill", "desc": "读取某个已装 skill 的 SKILL.md 完整指令，自己决定怎么照做", "args": '{"skill":"skill目录名"}'},
    {"name": "mcp_call", "desc": "调用本 Agent 的 MCP 工具；tool_name 留空则列出该 server 的工具", "args": '{"server":"server名","tool_name":"工具名","arguments":{}}'},
    {"name": "web_fetch", "desc": "抓取公开网页或 API 的正文", "args": '{"url":"https://..."}'},
    {"name": "web_search", "desc": "联网检索（engine=github 按 Star 查仓库；默认 ddg 查网页）", "args": '{"query":"...","engine":"github"}'},
    {"name": "write_artifact", "desc": "写交付成果（output/ 前缀）或写共享资料（shared/ 前缀，全体 Agent 立即可读）", "args": '{"path":"shared/资料名.md","content":"全文"}'},
    {"name": "register_artifact", "desc": "登记本机已生成的图片/3D/视频等产物（给文件绝对路径），复制副本进成果区并返回可点开的链接；原文件不动", "args": '{"path":"渲染产物的绝对路径"}'},
    {"name": "read_artifact", "desc": "读取已有成果或共享资料全文，支持 output/ 与 shared/ 前缀", "args": '{"path":"shared/资料名.md"}'},
    {"name": "list_artifacts", "desc": "列出全部成果与共享资料", "args": "{}"},
]


def tool_prompt():
    if not TOOLS_ENABLED:
        return ""
    lines = [
        "\n\n## 工具与能力（真实执行，由你自主决定）",
        "怎么处理这项任务由你自己决定：可以直接作答，也可以查资料、用自己装的 skill、调 MCP 工具，或组合使用。",
        "决定要用工具时，本轮只输出一个 JSON 对象（不要输出其他文字）：",
        '{"tool":"工具名","args":{...}}',
        "工作台会真实执行并把结果回填给你，之后你再输出最终正文。可用工具：",
    ]
    lines += ["- %s：%s；args %s" % (s["name"], s["desc"], s["args"]) for s in TOOL_SPECS]
    lines += ["自主决策：先看【本 Agent 自有能力】摘要，需要细节用 list_capabilities；"
              "想按某个 skill 的流程做就 read_skill 读完整指令；MCP 工具用 mcp_call（先 tool_name 留空看有哪些工具）。"
              "工作台不替你规定流程，也不会替你选择。",
              "路径规则：shared/ = 共享资料区（先生给的资料、可复用结论）；"
              "attachments/ = 先生提需求时附带的原始资料（只读，文本类用 read_artifact 传 attachments/... 读正文）；"
              "output/ 或不带前缀 = 本任务交付区。仅白名单后缀（.md/.html/.json/.csv/.svg/.txt/.yaml/.xml）。",
              "用 Blender 等外部工具生成了图片/模型/视频时，用 register_artifact 登记产物路径，"
              "工作台会复制进成果区并在看板给出链接；不要把二进制内容当文本写。",
              "附件纪律：【本需求附件与链接】列出先生随需求附上的文件与链接；链接用 web_fetch 打开取正文，"
              "图片/文档类只给路径与元信息，模型不能直读图像内容，不要假装看过。",
              "共享纪律：【团队共享上下文】里已直接给出共享资料正文，直接沿用即可，不要重复造已有资料；"
              "正文被截断或未注入的那几份，用 read_artifact 传 shared/... 取全文。"
              "产出可复用的新知识时写入 shared/，全体 Agent 与先生立即可见。",
              "约束：禁止内网地址与外发动作；同类检索不要重复调用；"
              "不需要工具时直接输出最终正文（不要输出 JSON）。"]
    return "\n".join(lines)


def extract_json(text, want=(), want_any=()):
    """扫描式提取首个合法 JSON 对象：用 JSONDecoder.raw_decode 逐字符定位，
    容忍嵌套花括号、字符串里的 }、前后废话、fenced code block 与多个对象。
    want 为必须存在的键；want_any 为至少存在一个的键。"""
    dec = json.JSONDecoder()
    s = text or ""
    for i, ch in enumerate(s):
        if ch != "{":
            continue
        try:
            obj, _ = dec.raw_decode(s[i:])
        except (ValueError, json.JSONDecodeError):
            continue
        if not isinstance(obj, dict):
            continue
        if all(k in obj for k in want) and (not want_any or any(k in obj for k in want_any)):
            return obj
    return None


def parse_tool_call(text):
    """从模型输出里解析工具指令，容忍 fenced code block 与前后缀文字。"""
    s = (text or "").strip()
    if not s:
        return None
    cands = re.findall(r"```(?:json)?\s*([\s\S]*?)```", s) + [s]
    for c in cands:
        obj = extract_json(c, want=("tool",))
        if obj and isinstance(obj.get("tool"), str):
            return {"tool": obj["tool"].strip(),
                    "args": obj.get("args") if isinstance(obj.get("args"), dict) else {}}
    return None


def execute_tool(name, args, tid=None, executor_id=None):
    """唯一工具执行入口：去重缓存 + 联网节流 + 结构化日志 + 群聊署名播报。"""
    t0 = time.perf_counter()
    args = args if isinstance(args, dict) else {}
    if name in CAP_TOOLS or name == "register_artifact":
        args = dict(args, _agent=executor_id or "", _tid=tid or "")   # 能力清单按 Agent 隔离，绝不串用别人的 skill/MCP
    key = (name, json.dumps(args, ensure_ascii=False, sort_keys=True))
    readonly = name in ("web_fetch", "web_search", "read_artifact", "list_artifacts",
                        "list_capabilities", "read_skill")
    # code 任务的工具写入重定向进独立 worktree，主工作区文件不受影响
    wt_target = None
    if name == "write_artifact" and tid and WORKTREE_ENABLED:
        t = TASKS.get(tid) or {}
        if t.get("kind") == "code":
            slot = next((s.get("slot") for s in (t.get("race_slots") or [])
                         if s.get("executor") == executor_id and s.get("status") == "RUNNING"), None)
            wt, _, _ = task_worktree(t, slot)
            rel = str(args.get("path") or "").strip().replace("\\", "/")
            if wt and rel and not rel.startswith(("output/", "shared/", "attachments/")):
                wt_target = (wt, rel, str(args.get("content", "")))
    cached = False
    if readonly:
        with TOOL_CACHE_LOCK:
            hit = TOOL_CACHE.get(key)
            if hit and time.time() - hit[0] < TOOL_CACHE_TTL:
                ok, text, cached = hit[1], hit[2], True
    if not cached:
        web = name in ("web_fetch", "web_search")
        if web:
            with TOOL_CACHE_LOCK:
                wait = TOOL_MIN_GAP - (time.time() - _LAST_WEB_TS[0])
            if wait > 0:
                time.sleep(min(wait, 3.0))
        fn = TOOL_FUNCS.get(name)
        if wt_target:
            try:
                ok, text = worktree_write(*wt_target)
            except Exception as ex:
                ok, text = False, "工具异常：" + redact(str(ex)[:240])
        elif not fn:
            ok, text = False, "未知工具：%s（可用：%s）" % (name, ", ".join(TOOL_FUNCS))
        else:
            try:
                ok, text = fn(args)
            except Exception as ex:
                ok, text = False, "工具异常：" + redact(str(ex)[:240])
        text = redact(str(text))[:WEB_MAX + 600]
        if web:
            with TOOL_CACHE_LOCK:
                _LAST_WEB_TS[0] = time.time()
        if readonly:
            with TOOL_CACHE_LOCK:
                TOOL_CACHE[key] = (time.time(), ok, text)
                if len(TOOL_CACHE) > TOOL_CACHE_MAX:
                    for k in sorted(TOOL_CACHE, key=lambda k: TOOL_CACHE[k][0])[:len(TOOL_CACHE) - TOOL_CACHE_MAX]:
                        TOOL_CACHE.pop(k, None)
    dur = int((time.perf_counter() - t0) * 1000)
    ai_log("INFO" if ok else "WARN", "TOOL_CALL", tid, agent=executor_id, role="tool",
           result="OK" if ok else "FAIL",
           summary="%s%s · %s" % (name, "（缓存）" if cached else "", text[:180]),
           duration_ms=dur,
           context={"tool": name, "args": sanitize(args, 1200), "ok": ok,
                    "cached": cached, "output_chars": len(text)})
    if tid:
        post_chat(executor_id or "scheduler", "tool", tid,
                  "%s %s%s：%s" % (name, "成功" if ok else "失败",
                                  "（缓存）" if cached else "", text[:260]), [], role="工具")
    if ok and name == "write_artifact" and not wt_target:
        invalidate_lists()
        p, pe = _artifact_path(args.get("path"))
        if p and _is_shared(p):
            who = executor_id or "scheduler"
            label, size = _artifact_label(p), p.stat().st_size
            log_shared(who, label, size)
            post_chat(who, "shared", tid or "GLOBAL",
                      "共享资料 %s（%d 字节）· 全体 Agent 可读" % (label, size), [], role="共享")
    if ok and name == "register_artifact":
        invalidate_lists()
        m = re.search(r"成果已登记：(\S+)（(\d+) 字节", text)
        if m and tid:
            log_event("ARTIFACT_REGISTERED", tid, {
                "path": m.group(1), "size": int(m.group(2)),
                "source": Path(str(args.get("path", ""))).name[:120],
            })
    return ok, text


def clip_utf8(s, max_bytes):
    """按 UTF-8 字节截断（与 tool_write_artifact 的 512KB 字节上限同口径），
    避免中文内容按字符截断后仍超字节上限被拒、静默无产出。"""
    b = str(s or "").encode("utf-8")
    if len(b) <= max_bytes:
        return str(s or "")
    return b[:max_bytes].decode("utf-8", errors="ignore")


def auto_artifact(tid, text, bid=None, round_no=1, suffix=""):
    """保底：任务最终文字产出按轮次落盘，不覆盖历史版本；竞速双槽用 suffix 区分。"""
    if not (text or "").strip():
        return ""
    folder = bid or "standalone"
    name = re.sub(r"[^A-Za-z0-9_-]", "", tid) or uuid.uuid4().hex[:8]
    rel = "%s/%s%s_R%d.md" % (folder, name, ("_" + suffix) if suffix else "", round_no)
    ok, res = tool_write_artifact({"path": rel, "content": clip_utf8(text, ARTIFACT_MAX - 64)})
    if not ok:
        return ""
    ai_log("INFO", "ARTIFACT_SAVED", tid, agent="scheduler", role="tool", result="OK",
           summary="产出落盘 output/" + rel, context={"path": "output/" + rel})
    return "output/" + rel


ARTIFACT_CT = {
    ".html": "text/html; charset=utf-8", ".md": "text/plain; charset=utf-8",
    ".txt": "text/plain; charset=utf-8", ".json": "application/json; charset=utf-8",
    ".csv": "text/csv; charset=utf-8", ".svg": "image/svg+xml",
    ".xml": "application/xml; charset=utf-8", ".yaml": "text/plain; charset=utf-8",
    ".yml": "text/plain; charset=utf-8", ".diff": "text/plain; charset=utf-8",
    ".png": "image/png", ".jpg": "image/jpeg", ".jpeg": "image/jpeg",
    ".gif": "image/gif", ".webp": "image/webp", ".bmp": "image/bmp",
    ".pdf": "application/pdf", ".blend": "application/octet-stream",
    ".stl": "application/octet-stream", ".obj": "application/octet-stream",
    ".glb": "model/gltf-binary", ".gltf": "model/gltf+json", ".mp4": "video/mp4",
}

# 需求附件：图片 / 文本 / PDF，单文件与单次数量都设上限
ATTACH_EXT = ARTIFACT_EXT | {".png", ".jpg", ".jpeg", ".gif", ".webp", ".bmp", ".pdf"}
ATTACH_CT = dict(ARTIFACT_CT, **{
    ".png": "image/png", ".jpg": "image/jpeg", ".jpeg": "image/jpeg",
    ".gif": "image/gif", ".webp": "image/webp", ".bmp": "image/bmp",
    ".pdf": "application/pdf",
})
ATTACH_IMG_EXT = {".png", ".jpg", ".jpeg", ".gif", ".webp", ".bmp", ".svg"}
ATTACH_MAX = 8 * 1024 * 1024
ATTACH_MAX_FILES = 5
MAX_BODY = 24 * 1024 * 1024


def _list_artifacts_uncached():
    """成果 + 共享资料统一清单；path 带 output/ 或 shared/ 前缀，可直接用于 /artifacts/。"""
    rows = []
    for root, prefix in ((OUTPUT_ROOT.resolve(), "output"), (SHARED_ROOT.resolve(), "shared")):
        if not root.exists():
            continue
        files = [p for p in root.rglob("*") if p.is_file()
                 and p.suffix.lower() in (ARTIFACT_EXT | BINARY_ARTIFACT_EXT)]
        for p in sorted(files, key=lambda x: x.stat().st_mtime, reverse=True):
            rel = p.relative_to(root).as_posix()
            parts = rel.split("/")
            stem = re.sub(r"_R\d+$", "", re.sub(r"\.[^.]+$", "", parts[-1]))
            rows.append({
                "path": prefix + "/" + rel, "name": parts[-1], "scope": prefix,
                "brief_id": parts[0] if prefix == "output" and len(parts) > 1 else "",
                "task_id": stem if prefix == "output" and stem.startswith("T-") else "",
                "size": p.stat().st_size,
                "mtime": datetime.fromtimestamp(p.stat().st_mtime).astimezone().isoformat(timespec="seconds"),
                "ext": p.suffix.lower(),
            })
    rows.sort(key=lambda x: x["mtime"], reverse=True)
    return rows


def list_artifacts():
    return _cached(_LIST_CACHE, _LIST_LOCK, "artifacts", LIST_CACHE_TTL, _list_artifacts_uncached)


# ---------- 共享资料层：文件、上下文、贡献记录，全体 Agent 共用 ----------

def log_shared(who, label, size):
    """共享资料写入记入 append-only 账本，重启后可回放贡献者。"""
    rec = {"ts": now(), "from": who, "path": label, "size": size}
    with DISK_LOCK:
        with SHARED_PATH.open("a", encoding="utf-8") as f:
            f.write(json.dumps(rec, ensure_ascii=False) + "\n")
    invalidate_lists()
    ai_log("INFO", "SHARED_WRITE", None, agent=who, role="shared", result="OK",
           summary="共享资料 " + label, context={"path": label, "size": size})


def shared_contributions():
    rows = []
    if not SHARED_PATH.exists():
        return rows
    for line in SHARED_PATH.read_text(encoding="utf-8").splitlines():
        try:
            rows.append(json.loads(line))
        except Exception:
            pass
    return rows


def _list_shared_files_uncached():
    """共享资料清单：路径、大小、时间、贡献者、首行摘要。"""
    root = SHARED_ROOT.resolve()
    contrib = {}
    for r in shared_contributions():
        contrib[r.get("path")] = r.get("from")
    rows = []
    if root.exists():
        for p in sorted(root.rglob("*")):
            if not (p.is_file() and p.suffix.lower() in ARTIFACT_EXT):
                continue
            label = _artifact_label(p)
            try:
                head = p.read_text(encoding="utf-8", errors="replace").strip().splitlines()
            except Exception:
                head = []
            preview = re.sub(r"\s+", " ", (head[0] if head else "")).lstrip("#> -*`")[:SHARED_PREVIEW]
            rows.append({
                "path": label, "name": p.name, "size": p.stat().st_size,
                "mtime": datetime.fromtimestamp(p.stat().st_mtime).astimezone().isoformat(timespec="seconds"),
                "from": contrib.get(label, "human"), "preview": preview,
            })
    rows.sort(key=lambda x: x["mtime"], reverse=True)
    return rows


def list_shared_files():
    return _cached(_LIST_CACHE, _LIST_LOCK, "shared", LIST_CACHE_TTL, _list_shared_files_uncached)


def _sender_label(who):
    if who in AGENT_MAP:
        return AGENT_MAP[who]["name"]
    return {"human": "先生", "scheduler": "调度器", "system": "调度器"}.get(who, who or "系统")


def short_line(s, n):
    return re.sub(r"\s+", " ", str(s or "")).strip()[:n]


def shared_context_block(task=None, full=False, agent_id=None):
    """每次执行/审核/拆解前自动注入的团队共享上下文。
    full=True 用于执行阶段：把共享资料正文直接注入，不靠模型主动调 read_artifact。
    审核/拆解用 full=False（只要索引），省 token。
    """
    if not SHARED_CONTEXT:
        return ""
    key = (bool(full), agent_id or "", (task or {}).get("id", ""), state_stamp())
    with _CTX_LOCK:
        hit = _CTX_CACHE.get(key)
        if hit and time.time() - hit[0] < CTX_CACHE_TTL:
            return hit[1]
    L = ["\n\n## 团队共享上下文（全体 Agent 共用，可直接复用）"]
    if agent_id and CAP_AUTO_DECIDE and agent_id in AGENT_MAP:
        sk, mc = agent_skills(agent_id), agent_mcp(agent_id)
        L.append("本 Agent 自有能力：已装 skill %d 个、MCP server %d 个（%s）。"
                 "用 list_capabilities 看清单、read_skill 读完整指令、mcp_call 调 MCP 工具；"
                 "是否使用、怎么用由你自主决定。" % (
                     len(sk), len(mc), ", ".join(list(mc)[:8]) or "无"))
    sf = list_shared_files()

    # 1. 共享资料正文：执行阶段自动注入，最优先，且有独立限额
    if full and sf:
        blk = ["共享资料正文（已自动注入；要更多细节再用 read_artifact）："]
        for f in sf[:SHARED_INJECT_FILES]:
            p, e = _artifact_path(f["path"], must_exist=True)
            if not p:
                continue
            try:
                body = p.read_text(encoding="utf-8", errors="replace").strip()
            except Exception:
                continue
            if len(body) > SHARED_INJECT_CHARS:
                body = body[:SHARED_INJECT_CHARS] + "\n…[本份已截断，需全文用 read_artifact]"
            blk.append("\n【%s｜贡献者 %s】\n%s" % (f["path"], _sender_label(f["from"]), body))
        if len(blk) > 1:
            L += blk

    # 2. 共享资料索引（磁盘目录为准，不受群聊窗口影响）
    if sf:
        L.append("共享资料 %d 份（用 read_artifact 传 shared/... 取全文）：" % len(sf))
        for f in sf[:SHARED_MAX_FILES]:
            L.append("- %s · %.1fKB · %s · %s" % (
                f["path"], f["size"] / 1024, _sender_label(f["from"]), f["preview"]))
    else:
        L.append("共享资料：暂无。可复用的结论/资料请写进 shared/ 供全体 Agent 使用。")

    # 3. 共享动态：从更大窗口单独保留，不被普通刷屏挤出 12 条限制
    shared_notes = [m for m in MESSAGES[-400:] if m.get("kind") == "shared"][-SHARED_KEEP_LINES:]
    if shared_notes:
        L.append("共享动态（近期写入，全体可见）：")
        for m in shared_notes:
            L.append("- %s：%s" % (_sender_label(m.get("from")), short_line(m.get("text"), 200)))

    # 本需求附件与链接（先生提需求时附带，优先级高于通用成果/群聊要点）
    if task and task.get("brief_id"):
        assets = brief_assets_block(task["brief_id"])
        if assets:
            L.append(assets.strip())

    arts = [a for a in list_artifacts() if a["scope"] == "output"]
    if arts:
        L.append("已有交付成果（read_artifact 可读）：")
        for a in arts[:12]:
            L.append("- %s · %s" % (a["path"], a["task_id"] or a["brief_id"] or ""))
    picks = [m for m in MESSAGES[-80:]
             if m.get("kind") != "shared" and
             (m.get("from") == "human" or m.get("kind") in
              ("brief", "note", "plan", "gate", "pass", "reject", "review"))]
    if picks:
        L.append("群聊近期要点：")
        for m in picks[-SHARED_CHAT_LINES:]:
            L.append("- %s：%s" % (_sender_label(m.get("from")), short_line(m.get("text"), 140)))
    if task and task.get("brief_id"):
        sibs = [x for x in TASKS.values()
                if x.get("brief_id") == task["brief_id"] and x["id"] != task["id"] and x.get("output")]
        if sibs:
            L.append("本需求其他任务的产出（避免重复劳动，直接沿用）：")
            for x in sibs[:4]:
                L.append("- [%s] %s：%s" % (x["status"], x["title"], short_line(x["output"], 420)))
    txt = "\n".join(L)
    if len(txt) > SHARED_CTX_MAX:
        txt = txt[:SHARED_CTX_MAX] + "\n…[共享上下文已截断]"
    with _CTX_LOCK:
        _CTX_CACHE[key] = (time.time(), txt)
        if len(_CTX_CACHE) > 64:
            for k in sorted(_CTX_CACHE, key=lambda k: _CTX_CACHE[k][0])[:len(_CTX_CACHE) - 64]:
                _CTX_CACHE.pop(k, None)
    return txt


def notes_block(task):
    notes = task.get("notes") or []
    return ("\n【群聊中先生补充的要求】\n" + "\n".join("- " + n for n in notes[-5:])) if notes else ""


def review_prompt(task, executor_id, reviewer_id):
    ex = AGENT_MAP[executor_id]["name"]
    rv = AGENT_MAP[reviewer_id]["name"]
    return (
        f"你是审核官 {rv}，负责审核由 {ex} 完成的任务。不要自己动手改文件，只做审核判断。\n\n"
        f"【任务标题】{task['title']}\n"
        f"【任务要求】{task['description'] or task['title']}{notes_block(task)}\n"
        f"【执行轮次】第 {task['round']} 轮\n"
        f"【执行者产出】\n{task['output'][:12000]}\n"
        + shared_context_block(task) + "\n"
        + worktree_review_block(task)
        + "\n请严格只输出一个 JSON 对象，不要 Markdown 代码块、不要其他文字：\n"
        '{"verdict":"PASS或REJECT","score":0到100的整数,"issues":["具体问题列表"],"summary":"一句话结论"}\n'
        "判定标准：是否真正完成任务、有无明显错误或遗漏、产出是否可交付，以及是否复用了共享资料。有实质问题就 REJECT。"
    )


def parse_verdict(text):
    obj = extract_json(text, want=("verdict",))
    if obj:
        v = str(obj.get("verdict", "")).upper()
        if v in ("PASS", "REJECT"):
            return {
                "verdict": v,
                "score": obj.get("score"),
                "issues": obj.get("issues", []),
                "summary": obj.get("summary", ""),
                "winner": str(obj.get("winner") or "").upper(),
                "score_a": obj.get("score_a"), "score_b": obj.get("score_b"),
                "parse": "json",
            }
    low = (text or "").upper()
    if "REJECT" in low and "PASS" not in low:
        return {"verdict": "REJECT", "score": None, "issues": [], "summary": text[:400], "parse": "keyword", "needs_human": True}
    if "PASS" in low and "REJECT" not in low:
        return {"verdict": "PASS", "score": None, "issues": [], "summary": text[:400], "parse": "keyword", "needs_human": True}
    return {"verdict": "UNKNOWN", "score": None, "issues": [], "summary": text[:400], "parse": "failed", "needs_human": True}


def execute_with_tools(tid, agent, prompt):
    """action/observation 循环：模型出工具指令 → 工作台真实执行 → 结果回填 → 最终正文。

    省 token：稳定前缀（角色 + 工具说明）放最前以命中各家 prompt cache；共享资料正文
    只在首轮注入，后续轮次换索引版；工具结果回填截断到 2000 字并注明可再读。
    """
    api_sys = agent.get("api_system", "你是一个靠谱的 AI 执行代理。")
    prefix = api_sys + "\n\n" + tool_prompt()
    ctx_full = shared_context_block(TASKS.get(tid), full=True, agent_id=agent["id"])
    ctx_light = shared_context_block(TASKS.get(tid), full=False, agent_id=agent["id"])
    no_tools = api_sys + ctx_light
    msgs = [
        {"role": "system", "content": prefix + ctx_full},
        {"role": "user", "content": prompt[:12000]},
    ]
    for step in range(MAX_TOOL_STEPS + 1):
        rc, text, e = call_openai_api_messages(agent, msgs)
        if rc != 0 or not text:
            return 1, "", e or "模型无有效返回"
        if step == 0:
            msgs[0] = {"role": "system", "content": prefix + ctx_light}
        call = parse_tool_call(text) if step < MAX_TOOL_STEPS else None
        if not call:
            if step == MAX_TOOL_STEPS and parse_tool_call(text):
                # 额度耗尽仍输出工具指令：去掉工具说明，强制再要一次纯正文
                clean = [dict(x) for x in msgs]
                clean[0] = {"role": "system", "content": no_tools}
                clean.append({"role": "user", "content":
                              "工具额度已用尽，禁止再输出 JSON 工具指令。请直接基于已有结果输出最终正文。"})
                rc2, text2, e2 = call_openai_api_messages(agent, clean)
                if rc2 == 0 and text2 and not parse_tool_call(text2):
                    return 0, text2.strip(), ""
            return 0, text.strip(), ""
        ok, res = execute_tool(call["tool"], call["args"], tid, agent["id"])
        brief = res[:2000]
        if len(res) > 2000:
            brief += "\n…[工具结果已截断，需要更多细节用 read_artifact / web_fetch 再查]"
        msgs.append({"role": "assistant", "content": text})
        msgs.append({"role": "user", "content":
                     "[工具 %s 执行结果]\n%s\n\n%s" % (
                         call["tool"], brief,
                         "工具额度已用尽，请直接输出最终正文。" if step >= MAX_TOOL_STEPS - 1
                         else "剩余工具额度 %d 次；请基于真实结果输出最终正文，仍需工具则继续只输出一个 JSON 工具指令。" % (MAX_TOOL_STEPS - step - 1))})
    return 1, "", "工具调用步数超限"


def do_execute(tid, executor_id, gen=None, slot=None):
    t = TASKS[tid]
    agent = AGENT_MAP[executor_id]
    t0 = time.perf_counter()

    def alive():
        """停滞重试后 gen 会变；旧线程的结果必须丢弃，不得回写或改状态。竞速槽看槽内 gen。"""
        if slot:
            s = race_slot(t, slot)
            return bool(s and s.get("gen") == gen and s.get("status") == "RUNNING")
        return gen is None or t.get("gen") == gen

    try:
        if LIVE:
            prompt = (t["description"] or t["title"]) + notes_block(t)
            if slot:
                prompt += ("\n【同题竞速】你是 %s 槽，独立完成本任务；另一槽由别的 Agent 同时在做，"
                           "不要参考或等待对方产出，审核官会比较两份产出选优。" % slot)
            wt0, _, _ = task_worktree(t, slot)
            isolated = bool(WORKTREE_ENABLED and t.get("kind") == "code" and wt0)
            cwd = Path(wt0) if isolated else agent.get("cwd", BASE)
            if isolated and TOOLS_ENABLED and CFG.get("backend") == "api":
                prompt += ("\n【worktree 隔离】本任务在独立 git worktree 里执行：write_artifact 的 path 直接写仓库内相对文件名"
                           "（如 src/main.py），工作台会重定向进该 worktree；只有要交付成果/共享资料时才写 output/ 或 shared/ 前缀。")
            if TOOLS_ENABLED and CFG.get("backend") == "api":
                rc, out, err = execute_with_tools(tid, agent, prompt)
            else:
                rc, out, err = run_agent(agent, prompt + shared_context_block(t, full=True, agent_id=executor_id), cwd)
            if rc != 0 or not out:
                if not alive():
                    return
                err_tail = err[-2000:] or f"exit={rc}，无有效产出"
                hint = ""
                if re.search(r"Authentication required|/login|MISSING_CREDENTIAL|API key|unauthorized", err_tail, re.I):
                    hint = ("（CLI 登录/凭据未就绪：到 /setup 完成「放行 reg.exe」与「/login」两步，"
                            "或切回 API 通道；详见配置页『CLI 直连就绪』）")
                elif re.search(r"404 Not Found|ResourceNotFound|unexpected status", err_tail, re.I):
                    hint = "（模型提供方接口不可用，请检查该 CLI 的模型配置）"
                log_event("EXEC_DONE", tid, dict({"output": out[:20000], "error": err_tail},
                                                 **({"slot": slot} if slot else {})))
                ai_log("ERROR", "AGENT_EXEC", tid, agent=executor_id, role="executor",
                       result="ERROR", summary=err_tail[:300],
                       duration_ms=int((time.perf_counter() - t0) * 1000),
                       context={"round": t["round"], "exit_code": rc})
                with LOCK:
                    if alive() and TASKS[tid]["status"] == "ASSIGNED":
                        change_state(tid, "BLOCKED", error=f"{agent['name']} 执行失败（exit={rc}）{hint}，需人工处理")
                        hold_brief_for_task(tid)
                return
        else:
            out = (f"[DRY-RUN] {agent['name']} 完成「{t['title']}」第 {t['round']} 轮执行"
                   f"{'（竞速 ' + slot + ' 槽）' if slot else ''}。"
                   f"产出摘要：已按任务要求给出方案与可检查的交付要点。")
            err = ""
        if not alive():
            return
        artifact = (auto_artifact(tid, out, t.get("brief_id"), t.get("round", 1),
                                  "race" + slot if slot else "") if (LIVE and out) else "")
        extra = {"slot": slot} if slot else {}
        if WORKTREE_ENABLED and t.get("kind") == "code":
            wt, br, _ = task_worktree(t, slot)
            if wt:
                stat, full = worktree_diff(wt)
                diff_rel = worktree_diff_artifact(t, full, str(slot).lower() if slot else "")
                extra["diff_stat"] = stat or "（worktree 内无文件改动）"
                if diff_rel:
                    post_chat(executor_id or "scheduler", "pass", tid,
                              "代码 diff 已落盘：" + diff_rel, [], role="成果")
        # EXEC_DONE 会把竞速槽状态从 RUNNING 改成 DONE 并清 gen；先用回写前的有效性判定
        was_alive = alive()
        log_event("EXEC_DONE", tid, dict({"output": out[:20000], "error": err[-2000:],
                                         "artifact": artifact}, **extra))
        ai_log("INFO", "AGENT_EXEC", tid, agent=executor_id, role="executor",
               result="OK", summary=out[:300],
               duration_ms=int((time.perf_counter() - t0) * 1000),
               context={"round": t["round"], "mode": "dry-run" if not LIVE else "live",
                        "artifact": artifact, "slot": slot})
    except Exception as e:
        if not alive():
            return
        log_event("EXEC_DONE", tid, dict({"output": "", "error": str(e)},
                                         **({"slot": slot} if slot else {})))
        ai_log("ERROR", "AGENT_EXEC", tid, agent=executor_id, role="executor",
               result="EXCEPTION", summary=str(e),
               duration_ms=int((time.perf_counter() - t0) * 1000), context={"round": t["round"]})
        with LOCK:
            if alive() and TASKS[tid]["status"] == "ASSIGNED":
                change_state(tid, "BLOCKED", error=f"{agent['name']} 调用异常：{e}")
                hold_brief_for_task(tid)
        return
    with LOCK:
        if was_alive and TASKS[tid]["status"] == "ASSIGNED":
            if slot:
                slots = t.get("race_slots") or []
                if all(s.get("status") in ("DONE", "FAILED") for s in slots):
                    rv = race_reviewer(t)
                    if rv:
                        change_state(tid, "REVIEW_WAIT", reviewer=rv)
                        post_chat("scheduler", "assign", tid,
                                  "竞速 A/B 双槽均已完成，交 @%s 对比审核选优。" %
                                  AGENT_MAP[rv]["name"], [rv], role="派单")
                    else:
                        log_event("REVIEW_DONE", tid, {"review": {
                            "verdict": "PASS", "score": 80, "issues": [],
                            "summary": "竞速双槽完成但审核环无第三位可用 Agent，跳过比选自动闭环",
                            "reviewer": "", "executor": executor_id, "round": t["round"]}})
                        change_state(tid, "DONE", reviewer="", error="")
                else:
                    post_chat(executor_id or "scheduler", "report", tid,
                              "竞速 %s 槽已完成，等待另一槽产出。" % slot, [], role="执行")
                return
            rv = ring_next(executor_id)
            if rv:
                change_state(tid, "REVIEW_WAIT", executor=executor_id, reviewer=rv)
            else:
                log_event("REVIEW_DONE", tid, {"review": {
                    "verdict": "PASS", "score": 80, "issues": [],
                    "summary": "审核环内暂无其他已就绪 Agent，跳过互审自动闭环",
                    "reviewer": "", "executor": executor_id, "round": t["round"]}})
                change_state(tid, "DONE", reviewer="", error="")


def do_review(tid, executor_id, reviewer_id, gen=None):
    t = TASKS[tid]
    agent = AGENT_MAP[reviewer_id]
    t0 = time.perf_counter()

    def alive():
        return gen is None or t.get("gen") == gen

    try:
        if LIVE:
            prompt = (race_review_prompt(t, reviewer_id) if (t.get("race") and t.get("race_slots"))
                      else review_prompt(t, executor_id, reviewer_id))
            rc, out, err = run_agent(agent, prompt, agent.get("cwd", BASE))
            if agent.get("out_flag") and '"verdict"' not in out:
                errs = []
                for line in out.splitlines():
                    try:
                        obj = json.loads(line)
                        if obj.get("type") == "error":
                            errs.append(str(obj.get("message", "")))
                    except Exception:
                        pass
                if errs:
                    err = (" | ".join(errs) + " | " + err).strip(" |")
            verdict = parse_verdict(out)
            if verdict["verdict"] == "UNKNOWN":
                verdict["error"] = err[-1000:]
        else:
            # 演示闭环：第 1 轮故意封驳一次，第 2 轮放行；竞速演示第 1 轮给 winner 走返工路径
            if t.get("race") and t.get("race_slots"):
                verdict = {"verdict": "REJECT", "score": 66, "winner": "A",
                           "score_a": 70, "score_b": 61,
                           "issues": ["两份产出都缺少可验证的验收标准"],
                           "summary": "A 略优但双双不合格，只重跑 A 槽，B 保留作对照", "parse": "dry-run"}
            elif t["round"] == 1:
                verdict = {
                    "verdict": "REJECT", "score": 62,
                    "issues": ["产出缺少可验证的验收标准，请补充具体检查项与交付物"],
                    "summary": "方向正确但交付不完整，封驳返工", "parse": "dry-run",
                }
            else:
                verdict = {
                    "verdict": "PASS", "score": 92,
                    "issues": [],
                    "summary": "已补齐验收标准，符合交付要求", "parse": "dry-run",
                }
    except Exception as e:
        verdict = {"verdict": "UNKNOWN", "issues": [], "summary": str(e), "parse": "exception", "needs_human": True}
    if not alive():
        return
    log_event("REVIEW_DONE", tid, {"review": dict(verdict, reviewer=reviewer_id, executor=executor_id, round=t["round"])})
    v = verdict.get("verdict")
    ai_log("INFO" if v == "PASS" else ("WARN" if v == "REJECT" else "ERROR"),
           "AGENT_REVIEW", tid, agent=reviewer_id, role="reviewer", result=v,
           summary=str(verdict.get("summary") or verdict.get("error") or "")[:300],
           duration_ms=int((time.perf_counter() - t0) * 1000),
           context={"round": t["round"], "score": verdict.get("score"),
                    "issues_count": len(verdict.get("issues") or []), "winner": verdict.get("winner"),
                    "score_a": verdict.get("score_a"), "score_b": verdict.get("score_b")})
    with LOCK:
        if not alive() or TASKS[tid]["status"] != "REVIEWING":
            return
        if t.get("race") and t.get("race_slots"):
            winner = str(verdict.get("winner") or "").upper()
            ws = race_slot(t, winner) if winner in ("A", "B") else None
            if not ws:
                change_state(tid, "BLOCKED", reviewer=reviewer_id,
                             error="竞速审核未给出有效 winner（A/B），触发人工闸门")
                hold_brief_for_task(tid)
                return
            loser = race_slot(t, "B" if winner == "A" else "A") or {}
            if verdict["verdict"] == "PASS" and not verdict.get("needs_human"):
                loser_path = race_loser_artifact(t, loser)
                log_event("RACE_WINNER", tid, {
                    "slot": winner, "executor": ws.get("executor"), "artifact": ws.get("artifact", ""),
                    "output": ws.get("output", ""), "worktree": ws.get("worktree", ""),
                    "branch": ws.get("branch", ""), "diff_stat": ws.get("diff_stat", ""),
                    "loser_artifact": loser_path, "summary": verdict.get("summary", ""),
                    "score_a": verdict.get("score_a"), "score_b": verdict.get("score_b")})
                change_state(tid, "DONE", reviewer=reviewer_id, error="")
            elif verdict["verdict"] == "REJECT" and t["round"] < MAX_ROUNDS and not verdict.get("needs_human"):
                change_state(tid, "REWORK_QUEUED", executor=None, reviewer=None,
                             round=t["round"] + 1, assignee=ws.get("executor"), race=False,
                             error="竞速双份均不合格，仅胜者 %s 槽返工（败者保留作对照）" % winner)
            else:
                reason = "审核格式无法解析" if verdict["verdict"] == "UNKNOWN" else (
                    "达到最大返工轮次" if verdict["verdict"] == "REJECT" else "审核未通过")
                change_state(tid, "BLOCKED", reviewer=reviewer_id, error=f"{reason}，触发人工闸门")
                hold_brief_for_task(tid)
            return
        if verdict["verdict"] == "PASS" and not verdict.get("needs_human"):
            change_state(tid, "DONE", reviewer=reviewer_id, error="")
        elif verdict["verdict"] == "REJECT" and t["round"] < MAX_ROUNDS and not verdict.get("needs_human"):
            change_state(tid, "REWORK_QUEUED", executor=None, reviewer=None, round=t["round"] + 1,
                         assignee=executor_id, error=f"被 {AGENT_MAP[reviewer_id]['name']} 封驳，打回返工")
        else:
            reason = "审核格式无法解析" if verdict["verdict"] == "UNKNOWN" else "达到最大返工轮次" if verdict["verdict"] == "REJECT" else "审核未通过"
            change_state(tid, "BLOCKED", reviewer=reviewer_id, error=f"{reason}，触发人工闸门")
            hold_brief_for_task(tid)


# ---------- 需求自治编排：先生只提需求，Agent 群里拆解 / 派单 / 互审 / 卡住问人 ----------

SENSITIVE_RE = re.compile(
    r"(删除|清空|格式化|覆盖).{0,12}(文件|目录|磁盘|照片|桌面|下载|个人)|"
    r"(发邮件|发消息|发送|公开|分享|发布|上线|部署|推到|提交到)\s*(给|到|上)?\s*(外部|网上|群|客户|生产|github|社交)|"
    r"(付款|支付|下单|购买|转账|充值|花钱)|"
    r"(读取|导出|打印|泄露).{0,10}(密钥|密码|token|api.?key|凭证)|"
    r"(rm\s+-rf|del\s+/[sq]|format\s+[a-z]:)",
    re.I,
)


def plan_prompt(text, answer="", bid=""):
    pool = ready_ids()
    ids = "/".join(pool)
    return (
        f"你是 {len(pool)} Agent 工作台的调度官，负责把先生的需求拆成可执行的子任务，并分派给已就绪的 Agent。\n"
        f"可选执行者 ID（必须从中选，或留空由系统轮询）：{ids}。\n"
        "互审规则：每个子任务完成后由环里的下一位 Agent 审核；一个 Agent 同时只能占一项任务，所以尽量把子任务均衡分给不同 Agent。\n"
        + agent_status_line() + "\n"
        + f"【先生提出的需求】{text[:4000]}\n"
        + brief_assets_block(bid) + "\n"
        + (f"【先生此前答复】{answer[:2000]}\n" if answer else "")
        + shared_context_block() + "\n"
        + "\n请严格只输出一个 JSON 对象，不要 Markdown 代码块、不要其他文字：\n"
        '{"need_clarification": false, "questions": [], "risk_flags": [], '
        '"summary": "一句话拆解说明", "tasks": [{"title": "简短任务名", '
        f'"description": "具体要做什么、交付什么", "assignee": "{ids} 或空", '
        '"acceptance": "可检查的验收标准", "depends_on": [], "priority": "normal", "kind": ""}]}\n'
        "规则：\n"
        "1. 拆成 1~5 个可由单个 Agent 一次完成并交付文字结果的子任务，不要自己写答案。\n"
        "1b. depends_on 填前面子任务的序号（从 1 开始，如 [1] 表示等第 1 项通过互审后再做）；无依赖填 []。priority 填 critical/high/normal/low。\n"
        "2. 需求有歧义、缺关键参数（目标/范围/格式/口径）或互相矛盾时，need_clarification 设 true，questions 写要问先生的问题，tasks 留空。\n"
        "3. 只要涉及对外发送/公开部署/删除个人文件/花钱/使用私密凭证，就在 risk_flags 里写明具体风险点，请先生确认后再执行。\n"
        "4. 每个子任务 description 里写清「不要读写无关文件」，acceptance 要可验证。\n"
        + ("5. 需要改动仓库源码文件的子任务把 kind 填 \"code\"（工作台会给它独立 worktree 与分支），其余留空。\n"
           "6. priority=critical 的重要方案/代码任务可把 race 填 true（双跑比选、约 2 倍 token）；其余留空。\n"
           if WORKTREE_ENABLED or RACE_ENABLED else "")
    )


def parse_plan(text):
    """容忍模型带前后缀、多个对象、嵌套花括号，扫描式提取含拆解字段的 JSON 对象。"""
    obj = extract_json(text, want_any=("tasks", "questions", "risk_flags", "summary"))
    if isinstance(obj, dict):
        raw = obj.get("tasks") or []
        tasks = []
        valid_ids = set(ready_ids())
        for x in raw[:6]:
            if not isinstance(x, dict):
                continue
            title = str(x.get("title") or "").strip()
            if not title:
                continue
            desc = str(x.get("description") or "").strip()
            acc = str(x.get("acceptance") or "").strip()
            if acc:
                desc = (desc + "\n【验收标准】" + acc).strip()
            assignee = str(x.get("assignee") or "").strip()
            if assignee not in valid_ids:
                assignee = None
            deps = []
            for n in (x.get("depends_on") or []):
                try:
                    n = int(n)
                    if 1 <= n <= len(raw):
                        deps.append(n)
                except Exception:
                    pass
            pr = str(x.get("priority") or "normal").strip().lower()
            if pr not in PRIORITY_RANK:
                pr = "normal"
            tasks.append({"title": title[:120], "description": desc[:3000],
                          "assignee": assignee, "depends_on": deps, "priority": pr,
                          "kind": "code" if str(x.get("kind") or "").strip().lower() == "code" else "",
                          "race": bool(x.get("race")) and pr == "critical"})
        qs = [str(q).strip() for q in (obj.get("questions") or []) if str(q).strip()][:6]
        flags = [str(f).strip() for f in (obj.get("risk_flags") or []) if str(f).strip()][:6]
        need = bool(obj.get("need_clarification")) or bool(qs) or bool(flags)
        if need or tasks:
            return {"need_human": need, "questions": qs, "risk_flags": flags,
                    "summary": str(obj.get("summary") or "")[:200], "tasks": tasks}
    return {"need_human": True, "questions": ["调度官拆解结果无法解析，请确认是否补充需求描述后重试"],
            "risk_flags": [], "summary": "拆解失败", "tasks": []}


def hold_brief_for_task(tid):
    """子任务触发人工闸门时，冻结同一需求下其余排队任务，整体停下来问先生。"""
    t = TASKS.get(tid) or {}
    bid = t.get("brief_id")
    b = BRIEFS.get(bid)
    if not b or b["status"] not in ("RUNNING", "QUEUED_BRIEF", "DECOMPOSING"):
        return
    log_brief("BRIEF_STATUS", bid, {
        "status": "WAITING_HUMAN",
        "gate_type": t.get("gate_type") or "执行/审核异常",
        "reason": f"子任务《{t.get('title', tid)}》触发人工闸门：{(t.get('error') or '')[:240]}",
    })


def brief_children(bid):
    return [t for t in TASKS.values() if t.get("brief_id") == bid]


def resume_brief_by_task(tid, act):
    """先生对闸门任务做放行/取消时，同步恢复或终止整个需求。"""
    bid = (TASKS.get(tid) or {}).get("brief_id")
    b = BRIEFS.get(bid)
    if not b or b["status"] != "WAITING_HUMAN":
        return
    if act == "approve":
        log_brief("BRIEF_STATUS", bid, {"status": "RUNNING", "reason": "先生已放行闸门任务，继续推进其余子任务"})
    else:
        log_brief("BRIEF_STATUS", bid, {"status": "CANCELLED", "reason": "先生取消了闸门任务，需求终止"})
        with LOCK:
            for x in brief_children(bid):
                if x["status"] not in ("DONE", "CANCELLED"):
                    log_event("STATE_CHANGED", x["id"], {"status": "CANCELLED", "error": "先生取消所属需求"})


CHAT_CANCEL_RE = re.compile(
    r"(取消需求|取消这个|取消该|终止需求|终止这个|不做了|别做了|放弃这个需求|不要继续|算了)", re.I)


def chat_confirm(text):
    """先生在群里回复即确认：等待人工的需求/闸门任务直接放行；明确取消则终止。
    返回本次触发的动作摘要，无待确认对象时返回 None（普通插话不受影响）。"""
    wait_briefs = [(b["id"], b["status"]) for b in BRIEFS.values()
                   if b["status"] in ("NEEDS_HUMAN", "WAITING_HUMAN")]
    blocked = [t["id"] for t in TASKS.values() if t["status"] == "BLOCKED"]
    if not wait_briefs and not blocked:
        return None
    cancel = bool(CHAT_CANCEL_RE.search(text))
    acted = []
    for bid, st in wait_briefs:
        if cancel:
            log_brief("BRIEF_STATUS", bid, {"status": "CANCELLED", "reason": "先生在群里回复取消，需求终止"})
            for x in brief_children(bid):
                if x["status"] not in ("DONE", "CANCELLED"):
                    log_event("STATE_CHANGED", x["id"], {"status": "CANCELLED", "error": "先生在群里取消所属需求"})
            acted.append({"type": "brief_cancel", "id": bid})
        else:
            nxt = "DECOMPOSING" if st == "NEEDS_HUMAN" else "RUNNING"
            log_brief("BRIEF_ANSWER", bid, {"answer": text[:2000], "next_status": nxt})
            acted.append({"type": "brief_answer", "id": bid, "next": nxt})
    for tid in [x for x in blocked if (TASKS.get(x) or {}).get("status") == "BLOCKED"]:
        log_event("HUMAN_DECISION", tid, {
            "status": "CANCELLED" if cancel else "DONE",
            "note": "先生在群里回复取消" if cancel else "先生在群里回复确认，人工放行",
        })
        resume_brief_by_task(tid, "cancel" if cancel else "approve")
        acted.append({"type": "task_cancel" if cancel else "task_approve", "id": tid})
    return {"cancel": cancel, "acted": acted}


def at_dispatch_task(text, aid):
    """群里 @ 点名派单：只认唯一且就绪的 Agent；同一句 60 秒内不重复，同题在途不重复。
    返回给先生的即时反馈；闸门回复优先，豆包桌面桥接不走这里。"""
    clean = text
    for a in CFG["agents"]:
        for tag in ("@" + a["id"], "@" + a["name"]):
            clean = re.sub(re.escape(tag), "", clean, flags=re.I)
    clean = clean.strip(" ：:，,、\n\t")
    if len(clean) < 4:
        return None
    title = re.split(r"[。；;\n]", clean, 1)[0].strip()[:60] or clean[:60]
    sig = hashlib.sha256(clean.lower().encode("utf-8")).hexdigest()[:16]
    nowts = time.time()
    with _AT_MEMO_LOCK:
        for k in [k for k, v in _AT_MEMO.items() if nowts - v > AT_DEDUP_SEC]:
            _AT_MEMO.pop(k, None)
        if len(_AT_MEMO) > 200:
            for k in sorted(_AT_MEMO, key=lambda k: _AT_MEMO[k])[:len(_AT_MEMO) - 200]:
                _AT_MEMO.pop(k, None)
        if sig in _AT_MEMO:
            return None
        _AT_MEMO[sig] = nowts
    with LOCK:
        for x in TASKS.values():
            if x["status"] not in ("DONE", "CANCELLED") and x.get("title") == title:
                return {"duplicate": True, "task_id": x["id"], "assignee": AGENT_MAP[aid]["name"]}
        tid = "T-" + datetime.now().strftime("%m%d-%H%M%S") + "-" + uuid.uuid4().hex[:4].upper()
        log_event("TASK_CREATED", tid, {
            "title": title,
            "description": clean[:2000] + "\n\n（来源：先生在群聊 @点名；处理方式由你自主决定，"
                           "需要调用自己安装的 skill / MCP 工具时直接调用；"
                           "若用 Blender 等外部工具生成了图片/模型，用 register_artifact 登记产物。）",
            "assignee": aid, "source": "chat_at",
        })
    return {"task_id": tid, "assignee": AGENT_MAP[aid]["name"], "duplicate": False}


def do_decompose(bid):
    b = BRIEFS.get(bid)
    if not b:
        return
    planner = b.get("planner")
    t0 = time.perf_counter()
    try:
        if LIVE:
            agent = AGENT_MAP[planner]
            rc, out, err = run_agent(agent, plan_prompt(b["text"], b.get("answer", ""), bid), agent.get("cwd", BASE))
            if rc != 0 or not out:
                raise RuntimeError((err or f"exit={rc}")[-500:])
            plan = parse_plan(out)
        else:
            # 演示模式：确定性拆成三项，覆盖已就绪 Agent 与全流程
            ids = ready_ids() or [a["id"] for a in CFG["agents"]]
            pick = lambda i: ids[i % len(ids)]
            plan = {
                "need_human": False, "questions": [], "risk_flags": [],
                "summary": f"演示拆解为 3 项独立子任务，交给 {len(ids)} 位已就绪 Agent 执行并环形互审",
                "tasks": [
                    {"title": f"拆解《{b['text'][:18]}》· 方案要点",
                     "description": f"围绕先生需求「{b['text'][:300]}」给出核心方案要点，不读写文件。", "assignee": pick(0)},
                    {"title": f"拆解《{b['text'][:18]}》· 风险清单",
                     "description": f"针对先生需求「{b['text'][:300]}」列出 3 条主要风险与规避建议，不读写文件。", "assignee": pick(1)},
                    {"title": f"拆解《{b['text'][:18]}》· 验收标准",
                     "description": f"为先生需求「{b['text'][:300]}」写出可逐条核对的验收清单，不读写文件。", "assignee": pick(2)},
                ],
            }
    except Exception as e:
        plan = {"need_human": True, "questions": [f"拆解环节出错：{str(e)[:240]}，请补充描述或检查模型配置"],
                "risk_flags": [], "summary": "拆解失败", "tasks": []}

    ai_log("INFO" if not plan["need_human"] else "WARN", "BRIEF_PLAN", bid, agent=planner,
           role="planner", result="OK" if not plan["need_human"] else "NEEDS_HUMAN",
           summary=plan["summary"], duration_ms=int((time.perf_counter() - t0) * 1000),
           context={"task_count": len(plan["tasks"]), "questions": plan["questions"], "risk_flags": plan["risk_flags"]})
    if plan["need_human"]:
        log_brief("BRIEF_HUMAN_ASK", bid, {
            "questions": plan["questions"] + ([f"涉及敏感操作需确认：{x}" for x in plan["risk_flags"]] if plan["summary"] != "拆解失败" else []),
            "risk_flags": plan["risk_flags"],
        })
        return
    log_brief("BRIEF_DECOMPOSED", bid, {
        "planner": planner, "summary": plan["summary"], "tasks": plan["tasks"],
        "questions": [], "risk_flags": [],
    })
    with LOCK:
        id_map = {}
        for idx, x in enumerate(plan["tasks"], 1):
            tid = "T-" + datetime.now().strftime("%m%d-%H%M%S") + "-" + uuid.uuid4().hex[:4].upper()
            deps = [id_map[n] for n in (x.get("depends_on") or []) if n in id_map]
            d = {"title": x["title"], "description": x["description"],
                 "assignee": x.get("assignee"), "brief_id": bid,
                 "deps": deps, "priority": x.get("priority", "normal")}
            if WORKTREE_ENABLED:
                d["kind"] = x.get("kind", "")
            if RACE_ENABLED:
                d["race"] = bool(x.get("race"))
            log_event("TASK_CREATED", tid, d)
            id_map[idx] = tid


def collect_brief_actions():
    """纯判定：只收集需求编排动作，不写盘（写盘放到 tick 的短锁里逐个执行）。"""
    acts = []
    for b in list(BRIEFS.values()):
        st = b["status"]
        if st in ("DECOMPOSING", "QUEUED_BRIEF") and not b.get("planner"):
            ids = ready_ids()
            if not ids:
                continue
            start = (EVENT_SEQ + len(BRIEFS)) % len(ids)
            aid = next((ids[(start + i) % len(ids)] for i in range(len(ids)) if BUSY.get(ids[(start + i) % len(ids)]) is None), None)
            if aid:
                acts.append(("brief_decompose", b["id"], aid))
        elif st == "RUNNING":
            kids = brief_children(b["id"])
            if kids and all(x["status"] == "DONE" for x in kids):
                acts.append(("brief_status", b["id"], "DONE", "全部 %d 项子任务通过互审" % len(kids)))
        elif st == "NEEDS_HUMAN" and b.get("questions") and SENSITIVE_RE.search(b.get("text", "")) and not b.get("risk_flags"):
            # 模型只问澄清但漏报敏感意图时的兜底闸门
            m = SENSITIVE_RE.search(b["text"])
            acts.append(("brief_human_ask", b["id"], b["questions"], [m.group(0)], "敏感授权"))
    return acts


def spawn(fn, *args):
    th = threading.Thread(target=fn, args=args, daemon=True)
    th.start()


def _finalize_exit():
    time.sleep(0.8)
    try:
        if SRV:
            SRV.server_close()
    except Exception:
        pass
    os._exit(0)          # 彻底释放端口、线程与句柄；账本已逐条落盘


def shutdown(reason="看板浏览器窗口已关闭"):
    """关闭模式：停调度、停桥接、还剪贴板、关 HTTP 端口、退出进程。"""
    global SHUTTING_DOWN, PAUSED
    with BROWSER_LOCK:
        if SHUTTING_DOWN:
            return False
        SHUTTING_DOWN = True
    PAUSED = True
    try:
        DD.stop()
    except Exception:
        pass
    try:
        ai_log("INFO", "SYSTEM_SHUTDOWN", summary="关闭模式：停止服务并释放资源", result="OK",
               context={"reason": reason, "port": SRV.server_address[1] if SRV else 0})
    except Exception:
        pass
    print("[workbench] shutdown: %s" % reason, flush=True)
    if SRV:
        spawn(SRV.shutdown)
    spawn(_finalize_exit)
    return True


def browser_watch():
    """浏览器租约守护：曾连过看板，且没有活跃标签的空窗持续整个宽限期才停服。

    用「空窗持续时间」而不是「某一瞬间 tabs 为空」判定，避免刷新页面时
    旧标签 pagehide 与新标签心跳之间的毫秒空窗被误判成关闭窗口。
    """
    empty_since = 0.0
    while not SHUTTING_DOWN:
        time.sleep(1.0)
        if not AUTO_CLOSE:
            empty_since = 0.0
            continue
        with BROWSER_LOCK:
            seen, tabs = BROWSER_SEEN, dict(BROWSER_TABS)
        if not seen:
            empty_since = 0.0
            continue
        now = time.time()
        alive = [t for t, ts in tabs.items() if now - ts <= GRACE_SEC]
        with BROWSER_LOCK:
            for t in list(BROWSER_TABS):
                if now - BROWSER_TABS[t] > GRACE_SEC * 3:
                    BROWSER_TABS.pop(t, None)
        if alive:
            empty_since = 0.0
            continue
        if not empty_since:
            empty_since = now
            continue
        if now - empty_since >= GRACE_SEC:
            shutdown("最后一个看板标签离开（空窗 %ds）" % GRACE_SEC)
            return


def collect_stall_actions():
    """纯判定：停滞扫描（参考 edict / Conductor），返回有界重试或升级人工闸门的动作。"""
    acts = []
    ts = time.time()
    for t in list(TASKS.values()):
        if t["status"] not in ("ASSIGNED", "REVIEWING"):
            continue
        try:
            last = datetime.fromisoformat(t["updated_at"]).timestamp()
        except Exception:
            continue
        if ts - last < STALL_SEC:
            continue
        retries = int(t.get("auto_retry") or 0)
        if retries < MAX_AUTO_RETRY:
            acts.append(("retry", t["id"], t["status"], retries + 1))
        else:
            acts.append(("block", t["id"], "停滞超过 %ds 且自动重试已用尽，触发人工闸门" % STALL_SEC))
    return acts


def deps_ready(t):
    """DAG 依赖：所有前置任务必须 DONE 才派发（参考 CrewAI task dependencies）。"""
    for dep in (t.get("deps") or []):
        d = TASKS.get(dep)
        if not d or d["status"] != "DONE":
            return False
    return True


def collect_dispatch_actions():
    """纯判定：DAG 依赖 → 优先级 → 严格单飞 → 环形互审；用本地预留表防止一轮双占。"""
    acts = []
    reserved = dict(BUSY)
    ordered = sorted(TASKS.values(), key=lambda x: (PRIORITY_RANK.get(x.get("priority"), 2), x["created_at"]))
    racing_active = sum(1 for x in TASKS.values() if x.get("race") and x.get("race_slots")
                        and x["status"] in ("ASSIGNED", "REVIEW_WAIT", "REVIEWING"))
    for t in ordered:
        if t["status"] in ("QUEUED", "REWORK_QUEUED"):
            bid = t.get("brief_id")
            if bid and (BRIEFS.get(bid) or {}).get("status") in ("WAITING_HUMAN", "NEEDS_HUMAN", "CANCELLED"):
                continue
            if not deps_ready(t):
                continue
            if RACE_ENABLED and t.get("race"):
                if t.get("race_slots"):
                    # 重启/停滞重试后：把 PENDING 槽重新派出去，不重建槽、不丢另一槽结果
                    pool = [a for a in ready_ids() if reserved.get(a) is None]
                    for s in t["race_slots"]:
                        if s.get("status") != "PENDING" or not pool:
                            continue
                        ex = s.get("executor") if s.get("executor") in pool else pool.pop(0)
                        pool = [a for a in pool if a != ex]
                        reserved[ex] = t["id"]
                        acts.append(("race_assign", t["id"], s["slot"], ex, uuid.uuid4().hex[:8]))
                    continue
                if racing_active >= RACE_MAX_PARALLEL:
                    runtime_notice("race-wait",
                                   "竞速并发已达上限 %d，任务排队等待空位。" % RACE_MAX_PARALLEL, t["id"])
                    continue
                pool = [a for a in ready_ids() if reserved.get(a) is None]
                if len(pool) < 3:
                    acts.append(("race_degrade", t["id"], "就绪 Agent 不足 3 位（2 执行 + 1 审核）"))
                    continue
                if QUOTA_AWARE:
                    pool = sorted(pool, key=_exec_rank)
                slots = [{"slot": sl, "executor": ex, "status": "PENDING", "output": "",
                          "artifact": "", "gen": "", "worktree": "", "branch": "", "diff_stat": ""}
                         for sl, ex in (("A", pool[0]), ("B", pool[1]))]
                acts.append(("race_init", t["id"], slots))
                for s in slots:
                    ex = s["executor"]
                    reserved[ex] = t["id"]
                    acts.append(("race_assign", t["id"], s["slot"], ex, uuid.uuid4().hex[:8]))
                racing_active += 1
                continue
            ex = pick_executor(t)
            if ex and reserved.get(ex) is None:
                reserved[ex] = t["id"]
                acts.append(("assign", t["id"], ex, uuid.uuid4().hex[:8]))
    for t in ordered:
        if t["status"] == "REVIEW_WAIT":
            if t.get("race") and t.get("race_slots"):
                rv = race_reviewer(t, reserved)
                if rv and reserved.get(rv) is None:
                    reserved[rv] = t["id"]
                    acts.append(("race_review", t["id"], rv, uuid.uuid4().hex[:8]))
                continue
            ex = t["executor"]
            rv = ring_next(ex)
            if rv and reserved.get(rv) is None:
                reserved[rv] = t["id"]
                acts.append(("review", t["id"], ex, rv, uuid.uuid4().hex[:8]))
    return acts


def run_action(act):
    """在调用方持有的短锁内二次校验状态并落盘；返回 (fn, args) 由 tick 在锁外 spawn。

    每次派单写入新的 generation 令牌，停滞重试时把 gen 清空，旧线程据此丢弃结果。
    """
    kind = act[0]
    if kind == "brief_decompose":
        _, bid, aid = act
        b = BRIEFS.get(bid)
        if not b or b["status"] not in ("DECOMPOSING", "QUEUED_BRIEF") or b.get("planner") or BUSY.get(aid) is not None:
            return None
        log_brief("BRIEF_DECOMPOSING", bid, {"planner": aid})
        return (do_decompose, (bid,))
    if kind == "brief_status":
        _, bid, status, reason = act
        b = BRIEFS.get(bid)
        kids = brief_children(bid)
        if not b or b["status"] != "RUNNING" or not (kids and all(x["status"] == "DONE" for x in kids)):
            return None
        log_brief("BRIEF_STATUS", bid, {"status": status, "reason": reason})
        return None
    if kind == "brief_human_ask":
        _, bid, questions, flags, gate = act
        b = BRIEFS.get(bid)
        if not b or b["status"] != "NEEDS_HUMAN" or b.get("risk_flags"):
            return None
        log_brief("BRIEF_HUMAN_ASK", bid, {"questions": questions, "risk_flags": flags, "gate_type": gate})
        return None
    if kind == "retry":
        _, tid, status, n = act
        t = TASKS.get(tid)
        if not t or t["status"] != status:
            return None
        log_event("AUTO_RETRY", tid, {"auto_retry": n, "reason": "停滞超过 %ds，自动重试第 %d 次" % (STALL_SEC, n)})
        if status == "ASSIGNED":
            extra = {}
            if t.get("race_slots"):
                slots = race_slots_copy(t)
                for s in slots:
                    if s.get("status") == "RUNNING":
                        s["status"], s["gen"] = "PENDING", ""
                extra["race_slots"] = slots
            change_state(tid, "QUEUED", executor=None, reviewer=None, auto_retry=n, gen="",
                         error="停滞 %ds，自动重试第 %d 次" % (STALL_SEC, n), **extra)
        else:
            change_state(tid, "REVIEW_WAIT", reviewer=None, auto_retry=n, gen="",
                         error="审核停滞 %ds，自动重试第 %d 次" % (STALL_SEC, n))
        post_chat("scheduler", "gate", tid,
                  "任务停滞 %ds，自动重试 %d/%d。" % (STALL_SEC, n, MAX_AUTO_RETRY), [], role="重试")
        return None
    if kind == "block":
        _, tid, reason = act
        t = TASKS.get(tid)
        if not t or t["status"] not in ("ASSIGNED", "REVIEWING"):
            return None
        change_state(tid, "BLOCKED", gen="", error=reason)
        hold_brief_for_task(tid)
        return None
    if kind == "race_init":
        _, tid, slots = act
        t = TASKS.get(tid)
        if not t or t["status"] not in ("QUEUED", "REWORK_QUEUED") or t.get("race_slots"):
            return None
        change_state(tid, t["status"], race_slots=slots)
        nm = lambda a: AGENT_MAP.get(a, {}).get("name", a)
        post_chat("scheduler", "dispatch", tid,
                  "竞速双跑：《%s》A @%s / B @%s 独立完成，第三位对比审核选优；约 2 倍 token。" %
                  (t.get("title", tid), nm(slots[0]["executor"]), nm(slots[1]["executor"])),
                  [s["executor"] for s in slots], role="派单")
        ai_log("INFO", "RACE_STARTED", tid, result="OK", summary="竞速双槽 A/B 建立",
               context={"slots": [s["executor"] for s in slots], "title": t.get("title")})
        return None
    if kind == "race_degrade":
        _, tid, reason = act
        t = TASKS.get(tid)
        if not t or not t.get("race") or t["status"] not in ("QUEUED", "REWORK_QUEUED"):
            return None
        change_state(tid, t["status"], race=False)
        post_chat("scheduler", "gate", tid,
                  "竞速任务《%s》降级为普通单跑：%s（不额外消耗 token）。" %
                  (t.get("title", tid), reason), [], role="竞速降级")
        ai_log("WARN", "RACE_DEGRADED", tid, result="DEGRADED", summary=reason,
               context={"title": t.get("title")})
        return None
    if kind == "race_assign":
        _, tid, slot, ex, gen = act
        t = TASKS.get(tid)
        if not t or t["status"] not in ("QUEUED", "REWORK_QUEUED", "ASSIGNED") or BUSY.get(ex) is not None:
            return None
        bid = t.get("brief_id")
        if bid and (BRIEFS.get(bid) or {}).get("status") in ("WAITING_HUMAN", "NEEDS_HUMAN", "CANCELLED"):
            return None
        if not deps_ready(t):
            return None
        slots = race_slots_copy(t)
        s = next((x for x in slots if x.get("slot") == slot), None)
        if not s or s.get("status") != "PENDING":
            return None
        if WORKTREE_ENABLED and t.get("kind") == "code":
            if s.get("worktree") and Path(s["worktree"]).is_dir():
                pass                            # 返工 / 重试复用同一槽 worktree
            elif git_repo():
                ok, d, br, err = worktree_create(tid, slot.lower())
                if not ok:
                    change_state(tid, "BLOCKED", gen="", error="竞速槽 worktree 创建失败：" + err)
                    hold_brief_for_task(tid)
                    return None
                s["worktree"], s["branch"] = str(d), br
            else:
                runtime_notice("wt-no-repo", "code 竞速任务：当前目录不是 git 仓库，worktree 隔离降级。", tid)
        s.update(executor=ex, status="RUNNING", gen=gen)
        BUSY[ex] = tid
        change_state(tid, "ASSIGNED", race_slots=slots, gen="", error="")
        post_chat("scheduler", "assign", tid,
                  "竞速 %s 槽 → @%s 接单（第 %d 轮），与另一槽并行独立执行。" %
                  (slot, AGENT_MAP[ex]["name"], t["round"]), [ex], role="派单")
        return (do_execute, (tid, ex, gen, slot))
    if kind == "race_review":
        _, tid, rv, gen = act
        t = TASKS.get(tid)
        if not t or t["status"] != "REVIEW_WAIT" or not (t.get("race") and t.get("race_slots")):
            return None
        if race_reviewer(t) != rv or BUSY.get(rv) is not None:
            return None
        BUSY[rv] = tid
        change_state(tid, "REVIEWING", reviewer=rv, gen=gen)
        return (do_review, (tid, None, rv, gen))
    if kind == "assign":
        _, tid, ex, gen = act
        t = TASKS.get(tid)
        if not t or t["status"] not in ("QUEUED", "REWORK_QUEUED") or BUSY.get(ex) is not None:
            return None
        bid = t.get("brief_id")
        if bid and (BRIEFS.get(bid) or {}).get("status") in ("WAITING_HUMAN", "NEEDS_HUMAN", "CANCELLED"):
            return None
        if not deps_ready(t):
            return None
        fields, werr = worktree_assign_fields(t)
        if werr:
            if "不是 git 仓库" in werr:
                runtime_notice("wt-no-repo",
                               "code 任务《%s》：当前目录不是 git 仓库，worktree 隔离降级为普通 output/ 流程。" %
                               t.get("title", tid), tid)
                fields = {}
            else:
                change_state(tid, "BLOCKED", gen="", error=werr)
                hold_brief_for_task(tid)
                return None
        BUSY[ex] = tid
        change_state(tid, "ASSIGNED", executor=ex, reviewer=ring_next(ex) or "", gen=gen,
                     error="", **fields)
        return (do_execute, (tid, ex, gen))
    if kind == "review":
        _, tid, ex, rv, gen = act
        t = TASKS.get(tid)
        if not t or t["status"] != "REVIEW_WAIT" or t.get("executor") != ex or ring_next(ex) != rv:
            return None
        if BUSY.get(rv) is not None:
            return None
        BUSY[rv] = tid
        change_state(tid, "REVIEWING", executor=ex, reviewer=rv, gen=gen)
        return (do_review, (tid, ex, rv, gen))
    return None


def tick():
    """调度主循环：锁内只做判定与收集，锁外逐动作短锁落盘并起线程，避免长时间持锁写盘堵住看板。"""
    while True:
        actions = []
        with LOCK:
            if not PAUSED:
                actions = collect_brief_actions() + collect_stall_actions() + collect_dispatch_actions()
        for act in actions:
            with LOCK:
                spec = run_action(act)
            if spec:
                spawn(spec[0], *spec[1])
        # 额度查询低频扫描（≥10 分钟一次/线路，由 quota_probe 自身节流）
        if QUOTA_AWARE and time.time() - _NEXT_QUOTA_SCAN[0] >= 30:
            _NEXT_QUOTA_SCAN[0] = time.time()
            try:
                local = load_agents_local()
                for aid in AGENT_MAP:
                    ov = local.get(aid) or {}
                    if isinstance(ov, dict) and ov.get("quota_url"):
                        rt = runtime_of(aid)
                        if time.time() - (rt["quota_checked_at"] or 0) >= QUOTA_POLL_SEC:
                            spawn(quota_probe, aid)
            except Exception:
                pass
        time.sleep(POLL)


class Handler(BaseHTTPRequestHandler):
    def log_message(self, fmt, *args):
        pass

    def _send(self, code, obj, content_type="application/json; charset=utf-8"):
        body = obj if isinstance(obj, bytes) else json.dumps(obj, ensure_ascii=False).encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", content_type)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(body)

    def _local_request(self):
        """本机服务的最小鉴权：Host 必须是回环地址，带 Origin 时必须是同域页面。
        可挡住恶意网页经 DNS rebinding 调用 /api/setup、/api/shutdown 等写接口，
        同时不破坏本机脚本（curl 无 Origin）与看板（同域 Origin）。"""
        host = (self.headers.get("Host") or "").lower()
        h = host.split(":", 1)[0].strip("[]")
        if h not in ("127.0.0.1", "localhost", "::1"):
            return False
        origin = self.headers.get("Origin")
        if origin and origin != "null":
            o = urlparse(origin)
            oh = (o.hostname or "").lower()
            if o.scheme not in ("http", "https") or oh not in ("127.0.0.1", "localhost", "::1"):
                return False
        return True

    def _body(self):
        n = int(self.headers.get("Content-Length", 0))
        if n > MAX_BODY:
            raise ValueError("请求体超过 24MB 上限")
        return json.loads(self.rfile.read(n).decode("utf-8")) if n else {}

    def do_GET(self):
        path = urlparse(self.path).path
        if path in ("/", "/index.html"):
            if HTML_PATH.exists():
                self._send(200, HTML_PATH.read_bytes(), "text/html; charset=utf-8")
            else:
                self._send(404, {"error": "index.html missing"})
        elif path == "/setup":
            if SETUP_HTML.exists():
                self._send(200, SETUP_HTML.read_bytes(), "text/html; charset=utf-8")
            else:
                self._send(404, {"error": "setup.html missing"})
        elif path == "/api/doubao/desktop":
            self._send(200, DD.status())
        elif path == "/api/browser/status":
            with BROWSER_LOCK:
                self._send(200, {"auto_close": AUTO_CLOSE, "seen": BROWSER_SEEN,
                                 "tabs": len(BROWSER_TABS),
                                 "heartbeat_sec": HEARTBEAT_SEC, "grace_sec": GRACE_SEC,
                                 "shutting_down": SHUTTING_DOWN})
        elif path == "/api/setup":
            env = load_local_env()
            agents_info = {}
            for a in CFG["agents"]:
                c = effective_api_config(a["id"])
                k = c["key"]
                agents_info[a["id"]] = {
                    "name": a["name"], "badge": a["badge"], "color": a["color"],
                    "model": c["model"], "base": c["base"],
                    "has_key": bool(k), "key_tail": ("****" + k[-4:]) if len(k) >= 4 else ("****" if k else ""),
                    "custom": c["custom"], "custom_keys": c["custom_keys"],
                    "ready": agent_ready(a["id"]), "ready_note": agent_ready_note(a["id"]),
                    "api_hint": a.get("api_hint", ""), "free_tier": bool(a.get("free_tier")),
                    "quota": {k: v for k, v in (load_agents_local().get(a["id"]) or {}).items()
                              if isinstance(v, str) and k.startswith("quota_") and k != "quota_checked_at"},
                }
            self._send(200, {
                "backend": CFG.get("backend", "cli"),
                "switches": {"quota_aware": QUOTA_AWARE, "worktree_enabled": WORKTREE_ENABLED,
                             "race_enabled": RACE_ENABLED},
                "quota_poll_sec": QUOTA_POLL_SEC, "rate_limit_cooldown_sec": RATE_COOLDOWN,
                "configured": bool(env.get("WORKBENCH_API_KEY")),
                "base": env.get("WORKBENCH_API_BASE", "https://api.deepseek.com/v1"),
                "model": env.get("WORKBENCH_API_MODEL", "deepseek-chat"),
                "key_tail": ("****" + env["WORKBENCH_API_KEY"][-4:]) if len(env.get("WORKBENCH_API_KEY", "")) >= 4 else "",
                "agents": agents_info,
            })
        elif path == "/api/cli/status":
            self._send(200, cli_readiness())
        elif path == "/api/state":
            q = parse_qs(urlparse(self.path).query)
            since = q.get("since", [None])[0]
            stamp = state_stamp()
            if since and since == stamp:
                self._send(200, {"unchanged": True, "stamp": stamp})
                return
            with LOCK:
                payload = {
                    "live": LIVE, "paused": PAUSED, "max_rounds": MAX_ROUNDS,
                    "stamp": stamp,
                    "log_count": LOG_SEQ,
                    "backend": CFG.get("backend", "cli"),
                    "configured": bool(load_local_env().get("WORKBENCH_API_KEY")),
                    "ring": RING, "busy": BUSY,
                    "runtime": runtime_snapshot(), "quota_aware": QUOTA_AWARE,
                    "worktree_enabled": WORKTREE_ENABLED, "race_enabled": RACE_ENABLED,
                    "at_dispatch_enabled": AT_DISPATCH_ENABLED,
                    "agents": [dict(id=a["id"], name=a["name"], badge=a["badge"], color=a["color"],
                                    model=effective_api_config(a["id"])["model"],
                                    custom=effective_api_config(a["id"])["custom"],
                                    ready=agent_ready(a["id"]), ready_note=agent_ready_note(a["id"]),
                                    free_tier=bool(a.get("free_tier")),
                                    skills=len(agent_skills(a["id"])), mcp=len(agent_mcp(a["id"])))
                               for a in CFG["agents"]],
                    "tasks": list(TASKS.values()),
                    "briefs": list(BRIEFS.values()),
                    "events": EVENTS[-120:],
                    "messages": MESSAGES[-200:],
                    "artifacts": list_artifacts(),
                    "attachments": list_attachments(),
                    "shared": list_shared_files(),
                    "desktop": DD.status(),
                    "auto_close": AUTO_CLOSE, "heartbeat_sec": HEARTBEAT_SEC,
                    "browser_tabs": len(BROWSER_TABS),
                    "references": CFG.get("references", []),
                }
            self._send(200, payload)
        elif path in ("/api/logs", "/logs/download"):
            q = parse_qs(urlparse(self.path).query)
            try:
                limit = max(1, min(int(q.get("limit", ["200"])[0]), 2000))
            except Exception:
                limit = 200
            lv = q.get("level", [None])[0]
            tid = q.get("task_id", [None])[0]
            ev = q.get("event", [None])[0]
            def _match(r):
                return ((not lv or r.get("level") == lv) and
                        (not tid or r.get("task_id") == tid) and
                        (not ev or r.get("event") == ev))
            rows = tail_jsonl(AI_LOG_PATH, limit, _match)
            if path == "/logs/download" or q.get("format", ["json"])[0] == "jsonl":
                body = "".join(json.dumps(r, ensure_ascii=False) + "\n" for r in rows)
                self._send(200, body.encode("utf-8"), "application/x-ndjson; charset=utf-8")
            else:
                self._send(200, {
                    "schema_version": 1,
                    "format": "JSONL (one self-contained JSON object per line, ISO-8601 +08:00 timestamp)",
                    "fields": ["seq", "ts", "epoch_ms", "level", "event", "task_id", "agent",
                               "agent_name", "role", "backend", "status", "result", "round",
                               "duration_ms", "metrics", "context", "summary"],
                    "redaction": "所有 API Key / Bearer / JWT / 密钥赋值均替换为 [REDACTED*]，不记录密钥与请求体",
                    "count": len(rows), "logs": rows,
                })
        elif path == "/api/chat":
            with LOCK:
                self._send(200, {"messages": MESSAGES[-200:]})
        elif path == "/api/artifacts":
            self._send(200, {"count": len(rows := list_artifacts()), "artifacts": rows})
        elif path == "/api/attachments":
            rows = list_attachments()
            self._send(200, {"count": len(rows), "attachments": rows})
        elif path == "/api/shared":
            q = parse_qs(urlparse(self.path).query)
            aid = q.get("agent", [None])[0]
            if aid not in AGENT_MAP:
                aid = None
            files = list_shared_files()
            ctx = shared_context_block(full=True, agent_id=aid)
            self._send(200, {"count": len(files), "files": files,
                             "contributions": shared_contributions()[-50:],
                             "context_agent": aid, "context_chars": len(ctx), "context": ctx})
        elif path.startswith("/artifacts/"):
            rel = unquote(path[len("/artifacts/"):])
            p, e = _artifact_path(rel, must_exist=True, binary=True)
            if e:
                self._send(404, {"error": e})
                return
            data = p.read_bytes()
            ct = ARTIFACT_CT.get(p.suffix.lower(), "application/octet-stream")
            self._send(200, data, ct)
        elif path.startswith("/attachments/"):
            rel = unquote(path[len("/attachments/"):])
            p, e = _attach_path(rel, must_exist=True)
            if e:
                self._send(404, {"error": e})
                return
            self._send(200, p.read_bytes(), ATTACH_CT.get(p.suffix.lower(), "application/octet-stream"))
        else:
            self._send(404, {"error": "not found"})

    def do_POST(self):
        global PAUSED, AUTO_CLOSE, BROWSER_SEEN
        path = urlparse(self.path).path
        if not self._local_request():
            self._send(403, {"error": "仅允许本机页面与本机脚本调用（Host/Origin 校验）"})
            return
        try:
            body = self._body()
        except Exception as e:
            self._send(400, {"error": str(e)})
            return
        if path == "/api/browser/heartbeat":
            tab = str(body.get("tab") or "default")[:64]
            with BROWSER_LOCK:
                BROWSER_SEEN = True
                BROWSER_TABS[tab] = time.time()
                n = len(BROWSER_TABS)
            self._send(200, {"ok": True, "tabs": n, "auto_close": AUTO_CLOSE,
                             "heartbeat_sec": HEARTBEAT_SEC})
            return
        if path == "/api/browser/leave":
            tab = str(body.get("tab") or "default")[:64]
            with BROWSER_LOCK:
                BROWSER_TABS.pop(tab, None)
                n = len(BROWSER_TABS)
            self._send(200, {"ok": True, "tabs": n})
            return
        if path == "/api/browser/auto_close":
            v = body.get("enabled")
            AUTO_CLOSE = v if isinstance(v, bool) else str(v).lower() in ("1", "true", "yes", "on")
            try:
                CFG["auto_close_on_browser_exit"] = AUTO_CLOSE
                with DISK_LOCK:
                    CONFIG_PATH.write_text(json.dumps(CFG, ensure_ascii=False, indent=2), encoding="utf-8")
            except Exception:
                pass
            self._send(200, {"ok": True, "auto_close": AUTO_CLOSE})
            return
        if path == "/api/shutdown":
            self._send(200, {"ok": shutdown("手动关闭"), "reason": "manual"})
            return
        if path.startswith("/api/doubao/desktop/"):
            tail = path.rsplit("/", 1)[-1]
            if tail == "toggle":
                kw = {}
                for k in ("enabled", "auto_capture", "auto_send"):
                    if k in body:
                        v = body[k]
                        kw[k] = v if isinstance(v, bool) else str(v).lower() in ("1", "true", "yes", "on")
                self._send(200, DD.set_options(**kw))
                return
            if tail == "cancel":
                self._send(200, DD.cancel())
                return
            if tail not in ("send", "answer"):
                self._send(404, {"error": "not found"})
                return
            text = str(body.get("text", "")).strip()
            tid = str(body.get("task_id", ""))
            if tail == "send":
                if not text:
                    text = desktop_prompt_from_chat()
                mode = body.get("mode")
                mode = mode if mode in ("copy", "send") else None
                ok, res = DD.prepare(text, tid, mode=mode)
                self._send(200 if ok else 400, res if ok else {"error": res})
                return
            msg, err = DD.ingest(text, tid)
            if err:
                self._send(400, {"error": err})
            else:
                self._send(200, {"ok": True, "msg": msg})
            return
        if path == "/api/setup":
            scope = str(body.get("scope", "global"))
            if scope == "quota":
                aid = str(body.get("agent_id", ""))
                if aid not in AGENT_MAP:
                    self._send(400, {"error": "未知的 Agent"})
                    return
                data = load_agents_local()
                ov = data.get(aid) or {}
                if not isinstance(ov, dict):
                    ov = {}
                for k in ("quota_url", "quota_ratio_path", "quota_remaining_path", "quota_total_path"):
                    if k not in body:
                        continue
                    v = str(body.get(k) or "").strip()[:300]
                    if v:
                        ov[k] = v
                    else:
                        ov.pop(k, None)
                if ov.get("quota_url"):
                    _, e = _safe_url(ov["quota_url"])
                    if e:
                        self._send(400, {"error": "额度查询地址不合法：" + e})
                        return
                data[aid] = ov
                save_agents_local(data)
                with RUNTIME_LOCK:
                    rt = runtime_of(aid)
                    rt["quota_checked_at"] = 0.0
                    rt["quota_remaining_ratio"] = None
                ai_log("INFO", "QUOTA_CONFIG", agent=aid, result="OK",
                       summary="额度查询配置已更新", context={"has_url": bool(ov.get("quota_url"))})
                self._send(200, {"ok": True, "agent_id": aid, "quota": {
                    k: v for k, v in ov.items() if k.startswith("quota_")}})
                return
            if scope == "clear_agent":
                aid = str(body.get("agent_id", ""))
                if aid not in AGENT_MAP:
                    self._send(400, {"error": "未知的 Agent"})
                    return
                data = load_agents_local()
                data.pop(aid, None)
                save_agents_local(data)
                self._send(200, {"ok": True, "agent_id": aid, "reset": True})
                return
            if scope == "agent":
                aid = str(body.get("agent_id", ""))
                if aid not in AGENT_MAP:
                    self._send(400, {"error": "未知的 Agent"})
                    return
                now_ov = load_agents_local().get(aid) or {}
                if not isinstance(now_ov, dict):
                    now_ov = {}
                key = str(body.get("key", "")).strip() or now_ov.get("key", "")
                base = str(body.get("base", "")).strip().rstrip("/") or now_ov.get("base", "")
                model = str(body.get("model", "")).strip() or now_ov.get("model", "")
                env = load_local_env()
                eff_key = key or env.get("WORKBENCH_API_KEY", "")
                eff_base = base or env.get("WORKBENCH_API_BASE", "https://api.deepseek.com/v1")
                eff_model = model or env.get("WORKBENCH_API_MODEL", "deepseek-chat")
                if AGENT_MAP[aid].get("free_tier"):
                    # 免费额度线路：只粘贴免费 Key 也能一键接入，其余自动沿用方舟默认值
                    base = base or "https://ark.cn-beijing.volces.com/api/v3"
                    model = model or "doubao-seed-2-2-turbo-261215"
                if AGENT_MAP[aid].get("requires_own_api") and not key:
                    msg = ("豆包走方舟免费额度：请粘贴免费申请的 ARK_API_KEY（Key 免费、不绑卡、额度内不收费），不能沿用共用 Key 冒充"
                           if AGENT_MAP[aid].get("free_tier") else
                           "该 Agent 需要专属线路与 Key：请填写接口地址与 API Key，不能沿用共用通道冒充")
                    self._send(400, {"error": msg})
                    return
                if not eff_key or not eff_base.startswith("http"):
                    self._send(400, {"error": "请先配置共用 Key，或在这里单独填写 Key 与接口地址"})
                    return
                ok, reply = api_ping(eff_key, eff_base, eff_model)
                if not ok:
                    self._send(400, {"error": reply})
                    return
                now_ov["key"] = key
                now_ov["base"] = base
                now_ov["model"] = model
                data = load_agents_local()
                data[aid] = now_ov
                save_agents_local(data)
                with LOCK:
                    cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
                    cfg["backend"] = "api"
                    CONFIG_PATH.write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")
                    CFG["backend"] = "api"
                self._send(200, {"ok": True, "agent_id": aid, "reply": reply, "model": eff_model, "base": eff_base})
                return
            key = str(body.get("key", "")).strip() or load_local_env().get("WORKBENCH_API_KEY", "")
            base = str(body.get("base", "https://api.deepseek.com/v1")).strip().rstrip("/")
            model = str(body.get("model", "deepseek-chat")).strip()
            if not key or not base.startswith("http"):
                self._send(400, {"error": "请填写有效的 API Key 和接口地址"})
                return
            ok, reply = api_ping(key, base, model)
            if not ok:
                self._send(400, {"error": reply})
                return
            LOCAL_ENV_PATH.write_text(
                f"WORKBENCH_API_KEY={key}\nWORKBENCH_API_BASE={base}\nWORKBENCH_API_MODEL={model}\n",
                encoding="utf-8",
            )
            try:
                LOCAL_ENV_PATH.chmod(0o600)
            except Exception:
                pass
            invalidate_keys()
            with LOCK:
                cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
                cfg["backend"] = "api"
                CONFIG_PATH.write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")
                CFG["backend"] = "api"
            self._send(200, {"ok": True, "reply": reply, "base": base, "model": model})
            return
        m = re.match(r"^/api/tasks/([^/]+)/worktree$", path)
        if m:
            # git 操作放在调度锁外，避免阻塞看板；事件落盘由 log_event 自行加锁
            self._send(200, worktree_human_action(m.group(1), str(body.get("action", ""))))
            return
        if path == "/api/backend":
            b = body.get("backend")
            if b not in ("cli", "api"):
                self._send(400, {"error": "backend must be cli or api"})
                return
            with LOCK:
                cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
                cfg["backend"] = b
                CONFIG_PATH.write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")
                CFG["backend"] = b
            cr = cli_readiness() if b == "cli" else None
            self._send(200, {"ok": True, "backend": b,
                             "cli_ready": cr["ready"] if cr else None,
                             "cli_steps": cr["steps"] if cr else []})
            return
        if path == "/api/cli/login":
            ok, info = launch_cli_login()
            self._send(200, {"ok": ok, "cmd": cli_login_command(), "detail": info})
            return
        if path == "/api/cli/confirm":
            key = str(body.get("key", ""))
            if key not in ("reg_allowed", "logged_in"):
                self._send(400, {"error": "key must be reg_allowed or logged_in"})
                return
            with LOCK:
                st = load_cli_state()
                st[key] = bool(body.get("value", True))
                st[key + "_at"] = now()
                CLI_STATE_PATH.write_text(json.dumps(st, ensure_ascii=False, indent=2), encoding="utf-8")
            ai_log("INFO", "CLI_READY_CONFIRM", "", result="OK",
                   summary="先生确认 %s=%s" % (key, st[key]), context={key: st[key]})
            self._send(200, {"ok": True, **cli_readiness()})
            return
        with LOCK:
            if path == "/api/shared":
                name = str(body.get("path", "")).strip().replace("\\", "/")
                content = str(body.get("content", ""))
                if not name or not content.strip():
                    self._send(400, {"error": "请填写文件名与内容"})
                    return
                rel = name if name.startswith("shared/") else "shared/" + name
                ok, res = tool_write_artifact({"path": rel, "content": content})
                if not ok:
                    self._send(400, {"error": res})
                    return
                p, _ = _artifact_path(rel)
                label, size = _artifact_label(p), p.stat().st_size
                log_shared("human", label, size)
                post_chat("human", "shared", "GLOBAL",
                          "共享资料 %s（%d 字节）· 全体 Agent 可读" % (label, size), [], role="共享")
                self._send(200, {"ok": True, "path": label, "size": size})
                return
            if path == "/api/briefs":
                text = str(body.get("text", "")).strip()
                if not text:
                    self._send(400, {"error": "请填写需求内容"})
                    return
                links, e = normalize_links(body.get("links") or [])
                if e:
                    self._send(400, {"error": e})
                    return
                bid = "B-" + datetime.now().strftime("%m%d-%H%M%S") + "-" + uuid.uuid4().hex[:4].upper()
                atts, e = save_brief_attachments(bid, body.get("attachments") or [])
                if e:
                    self._send(400, {"error": e})
                    return
                data = {"text": text[:4000]}
                if atts:
                    data["attachments"] = atts
                if links:
                    data["links"] = links
                log_brief("BRIEF_CREATED", bid, data)
                m = SENSITIVE_RE.search(text)
                if m:
                    log_brief("BRIEF_HUMAN_ASK", bid, {
                        "questions": ["需求涉及对外发送 / 删除个人文件 / 付费 / 私密凭证等敏感动作，请先确认授权范围"],
                        "risk_flags": ["命中敏感词：「" + m.group(0) + "」"],
                        "gate_type": "敏感授权",
                    })
                if atts or links:
                    post_chat("human", "attachment", bid,
                              "随需求附上：附件 %d 份%s、参考链接 %d 条%s" % (
                                  len(atts), ("（" + "、".join(a["name"] for a in atts[:3]) + "）") if atts else "",
                                  len(links), ("（" + links[0][:60] + "）") if links else ""),
                              [], role="附件")
                ai_log("INFO", "BRIEF_ATTACH", bid, agent="human", role="human", result="OK",
                       summary="需求附带 %d 份附件、%d 条链接" % (len(atts), len(links)),
                       context={"attachments": [a["path"] for a in atts], "links": links})
                PAUSED = False
                self._send(200, {"ok": True, "brief_id": bid, "status": BRIEFS[bid]["status"],
                                 "attachments": atts, "links": links})
                return
            m = re.match(r"^/api/briefs/([^/]+)/(answer|cancel)$", path)
            if m:
                bid, act = m.groups()
                b = BRIEFS.get(bid)
                if not b:
                    self._send(404, {"error": "brief not found"})
                    return
                if act == "answer":
                    ans = str(body.get("answer", "")).strip()
                    if not ans:
                        self._send(400, {"error": "请填写答复内容"})
                        return
                    nxt = "DECOMPOSING" if b["status"] == "NEEDS_HUMAN" else "RUNNING"
                    log_brief("BRIEF_ANSWER", bid, {"answer": ans[:2000], "next_status": nxt})
                    PAUSED = False
                    self._send(200, {"ok": True, "brief_id": bid, "status": nxt})
                else:
                    log_brief("BRIEF_STATUS", bid, {"status": "CANCELLED", "reason": "先生主动取消需求"})
                    for x in brief_children(bid):
                        if x["status"] not in ("DONE", "CANCELLED"):
                            log_event("STATE_CHANGED", x["id"], {"status": "CANCELLED", "error": "先生取消所属需求"})
                    self._send(200, {"ok": True, "brief_id": bid, "status": "CANCELLED"})
                return
            if path == "/api/tasks":
                title = str(body.get("title", "")).strip()
                if not title:
                    self._send(400, {"error": "title required"})
                    return
                tid = "T-" + datetime.now().strftime("%m%d-%H%M%S") + "-" + uuid.uuid4().hex[:4].upper()
                d = {"title": title, "description": str(body.get("description", "")).strip(),
                     "assignee": body.get("assignee") or None}
                if WORKTREE_ENABLED:
                    d["kind"] = "code" if str(body.get("kind", "")).strip().lower() == "code" else ""
                if RACE_ENABLED:
                    d["race"] = bool(body.get("race"))
                log_event("TASK_CREATED", tid, d)
                self._send(200, {"ok": True, "task_id": tid})
            elif path == "/api/demo":
                samples = body.get("tasks") or [
                    {"title": "起草工作台验收清单", "description": "列出四 Agent 互审流程的 5 条验收标准与交付物，供其他 Agent 审核"},
                    {"title": "检查任务队列并发规则", "description": "核查是否存在同一 Agent 同时处理两项任务的风险，给出结论与改进建议"},
                    {"title": "评审任务看板信息层级", "description": "从可读性角度评审看板卡片应包含哪些字段，给出精简建议"},
                ]
                ids = []
                for s in samples:
                    tid = "T-" + datetime.now().strftime("%m%d-%H%M%S") + "-" + uuid.uuid4().hex[:4].upper()
                    log_event("TASK_CREATED", tid, {"title": s["title"], "description": s.get("description", ""), "assignee": None})
                    ids.append(tid)
                self._send(200, {"ok": True, "task_ids": ids})
            elif path == "/api/chat":
                text = str(body.get("text", "")).strip()
                if not text:
                    self._send(400, {"error": "text required"})
                    return
                mentions = []
                low = text.lower()
                for a in CFG["agents"]:
                    if ("@" + a["id"]) in low or ("@" + a["name"].lower()) in low:
                        mentions.append(a["id"])
                tid = body.get("task_id")
                if not tid:
                    waiting = [b["id"] for b in BRIEFS.values()
                               if b["status"] in ("NEEDS_HUMAN", "WAITING_HUMAN")]
                    if waiting:
                        tid = waiting[-1]   # 有闸门时，回复归属到该需求话题，便于同话题查看
                    else:
                        active = [t for t in TASKS.values() if t["status"] not in ("DONE", "CANCELLED")]
                        tid = active[-1]["id"] if active else (list(TASKS)[-1] if TASKS else "GLOBAL")
                log_event("HUMAN_NOTE", tid, {"text": text[:2000], "mentions": mentions})
                desktop = None
                if "doubao" in mentions and DD.status().get("enabled"):
                    ok, res = DD.prepare(desktop_prompt_from_chat(), tid)
                    desktop = {"bridged": ok}
                    if ok:
                        desktop.update(res)
                    else:
                        desktop["error"] = res
                confirmation = chat_confirm(text)
                if confirmation:
                    PAUSED = False
                dispatch = None
                if (AT_DISPATCH_ENABLED and not confirmation and len(mentions) == 1
                        and mentions[0] != "doubao" and agent_ready(mentions[0])):
                    dispatch = at_dispatch_task(text, mentions[0])
                self._send(200, {"ok": True, "task_id": tid, "mentions": mentions,
                                 "confirmation": confirmation, "desktop": desktop,
                                 "dispatch": dispatch})
            elif path == "/api/control":
                action = body.get("action")
                if action == "resume":
                    PAUSED = False
                elif action == "pause":
                    PAUSED = True
                self._send(200, {"ok": True, "paused": PAUSED})
            elif re.match(r"^/api/tasks/([^/]+)/(approve|cancel)$", path):
                tid, act = re.match(r"^/api/tasks/([^/]+)/(approve|cancel)$", path).groups()
                if tid not in TASKS:
                    self._send(404, {"error": "task not found"})
                    return
                status = "DONE" if act == "approve" else "CANCELLED"
                log_event("HUMAN_DECISION", tid, {"status": status, "note": body.get("note", "人工放行" if act == "approve" else "人工取消")})
                resume_brief_by_task(tid, act)
                self._send(200, {"ok": True, "status": status})
            else:
                self._send(404, {"error": "not found"})


def main():
    global LIVE, PAUSED, LOG_SEQ, SRV
    if AI_LOG_PATH.exists():
        with AI_LOG_PATH.open("r", encoding="utf-8") as f:
            LOG_SEQ = sum(1 for line in f if line.strip())
    ap = argparse.ArgumentParser()
    ap.add_argument("--live", action="store_true", help="真实调用各 Agent 的 API/CLI（默认 dry-run 演示）")
    ap.add_argument("--port", type=int, default=8765)
    ap.add_argument("--start", action="store_true", help="启动后立即开始派单")
    ap.add_argument("--cli", action="store_true", help="切回各 Agent 的本机 CLI 适配器")
    args = ap.parse_args()
    if args.cli:
        cfg = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
        cfg["backend"] = "cli"
        CONFIG_PATH.write_text(json.dumps(cfg, ensure_ascii=False, indent=2), encoding="utf-8")
        CFG["backend"] = "cli"
    LIVE = args.live
    PAUSED = not args.start
    replay()
    DD._on_reply = desktop_reply
    DD._log = lambda level, event, summary="", **kw: ai_log(level, event, summary=summary, **kw)
    DD.start()
    spawn(tick)
    spawn(browser_watch)
    print(f"[workbench] {'LIVE' if LIVE else 'DRY-RUN'} | http://127.0.0.1:{args.port} | paused={PAUSED}", flush=True)
    srv = ThreadingHTTPServer(("127.0.0.1", args.port), Handler)
    srv.daemon_threads = True
    SRV = srv
    try:
        srv.serve_forever()
    finally:
        srv.server_close()


if __name__ == "__main__":
    main()
