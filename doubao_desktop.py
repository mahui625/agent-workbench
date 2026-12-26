#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""豆包桌面版 ↔ 工作台群聊桥接（Windows，标准库零依赖）。

不申请任何 API Key、不改动豆包客户端、不读它的登录态：
- 出站：把群聊消息/任务提示写进剪贴板，可选激活豆包窗口粘贴回车。
- 入站：先生在豆包回答上点「复制」，剪贴板变化被捕获后自动回灌群聊（署名 豆包）。
- 防误灌：只在「等待豆包回答」状态接受剪贴板新内容，且与发出的提示不同。
"""
import ctypes
import json
import os
import threading
import time
from ctypes import wintypes
from pathlib import Path

BASE = Path(__file__).resolve().parent
STATE_PATH = BASE / "desktop.local.json"   # 只存开关，不存任何凭据

LOCK = threading.RLock()
_STOP = threading.Event()
_saved_clip = None        # 第一次写剪贴板前先生的原内容


def _init_win32():
    """统一 64 位函数签名，避免句柄被截断成 32 位（否则 SetClipboardData 恒失败）。"""
    if os.name != "nt":
        return
    u, k = ctypes.windll.user32, ctypes.windll.kernel32
    for fn, args, res in (
        (u.OpenClipboard, [wintypes.HWND], wintypes.BOOL),
        (u.CloseClipboard, [], wintypes.BOOL),
        (u.EmptyClipboard, [], wintypes.BOOL),
        (u.GetClipboardData, [wintypes.UINT], wintypes.HANDLE),
        (u.SetClipboardData, [wintypes.UINT, wintypes.HANDLE], wintypes.HANDLE),
        (u.GetForegroundWindow, [], wintypes.HWND),
        (u.GetWindowTextLengthW, [wintypes.HWND], ctypes.c_int),
        (u.GetWindowTextW, [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int], ctypes.c_int),
        (u.GetClassNameW, [wintypes.HWND, wintypes.LPWSTR, ctypes.c_int], ctypes.c_int),
        (u.IsWindowVisible, [wintypes.HWND], wintypes.BOOL),
        (u.GetWindowThreadProcessId, [wintypes.HWND, ctypes.POINTER(wintypes.DWORD)], wintypes.DWORD),
        (k.GlobalAlloc, [wintypes.UINT, ctypes.c_size_t], wintypes.HANDLE),
        (k.GlobalLock, [wintypes.HANDLE], ctypes.c_void_p),
        (k.GlobalUnlock, [wintypes.HANDLE], wintypes.BOOL),
        (k.GlobalSize, [wintypes.HANDLE], ctypes.c_size_t),
        (k.OpenProcess, [wintypes.DWORD, wintypes.BOOL, wintypes.DWORD], wintypes.HANDLE),
        (k.CloseHandle, [wintypes.HANDLE], wintypes.BOOL),
        (k.QueryFullProcessImageNameW,
         [wintypes.HANDLE, wintypes.DWORD, wintypes.LPWSTR, ctypes.POINTER(wintypes.DWORD)], wintypes.BOOL),
    ):
        fn.argtypes, fn.restype = args, res


_init_win32()

REPLY_TIMEOUT = 300.0        # 等待回答超时（秒）
_on_reply = None             # 由 workbench 注入：fn(text, task_id)
_log = None                  # 由 workbench 注入：fn(level, event, summary, **extra)

_state = {
    "enabled": True,          # 总开关
    "auto_capture": True,     # 自动捕获豆包「复制」的回答
    "auto_send": False,       # 自动激活豆包窗口粘贴回车（会短暂抢焦点，默认关）
    "waiting": False,
    "pending_text": "",
    "pending_task_id": "",
    "sent_at": 0.0,
    "sent": False,
    "last_mode": "",
    "last_reply": "",
    "last_error": "",
    "window_found": False,
}


# ---------------------------------------------------------------- 开关持久化
def _load():
    try:
        d = json.loads(STATE_PATH.read_text(encoding="utf-8"))
        if isinstance(d, dict):
            for k in ("enabled", "auto_capture", "auto_send"):
                if isinstance(d.get(k), bool):
                    _state[k] = d[k]
    except Exception:
        pass


def _save():
    try:
        with LOCK:
            d = {k: _state[k] for k in ("enabled", "auto_capture", "auto_send")}
        STATE_PATH.write_text(json.dumps(d, ensure_ascii=False, indent=2), encoding="utf-8")
    except Exception:
        pass


_load()


def set_options(**kw):
    changed = False
    with LOCK:
        for k in ("enabled", "auto_capture", "auto_send"):
            if k in kw and isinstance(kw[k], bool) and _state[k] != kw[k]:
                _state[k] = kw[k]
                changed = True
        if not _state["enabled"]:
            _state["waiting"] = False
    if changed:
        _save()
    return status()


# ---------------------------------------------------------------- 剪贴板
def _clip_get():
    """返回剪贴板文本；None 表示读取失败（被占用或非 Windows）。"""
    if os.name != "nt":
        return None
    u, k = ctypes.windll.user32, ctypes.windll.kernel32
    u.OpenClipboard.argtypes = [wintypes.HWND]
    u.GetClipboardData.restype = wintypes.HANDLE
    k.GlobalLock.restype = ctypes.c_void_p
    for _ in range(4):
        if u.OpenClipboard(0):
            break
        time.sleep(0.08)
    else:
        return None
    try:
        h = u.GetClipboardData(13)  # CF_UNICODETEXT
        if not h:
            return ""
        p = k.GlobalLock(h)
        if not p:
            return ""
        try:
            n = k.GlobalSize(h)
            return ctypes.wstring_at(p, n // 2).split("\x00")[0]
        finally:
            k.GlobalUnlock(h)
    except Exception:
        return None
    finally:
        u.CloseClipboard()


def _clip_set(text):
    if os.name != "nt":
        return False
    u, k = ctypes.windll.user32, ctypes.windll.kernel32
    k.GlobalAlloc.argtypes = [wintypes.UINT, ctypes.c_size_t]
    k.GlobalAlloc.restype = wintypes.HANDLE
    for _ in range(4):
        if u.OpenClipboard(0):
            break
        time.sleep(0.08)
    else:
        return False
    try:
        u.EmptyClipboard()
        n = (len(text) + 1) * 2
        h = k.GlobalAlloc(2, n)  # GMEM_MOVEABLE
        if not h:
            return False
        p = k.GlobalLock(h)
        if not p:
            return False
        try:
            ctypes.memmove(p, ctypes.create_unicode_buffer(text), n)
        finally:
            k.GlobalUnlock(h)
        return bool(u.SetClipboardData(13, h))
    except Exception:
        return False
    finally:
        u.CloseClipboard()


# ---------------------------------------------------------------- 窗口
def _win_exe(pid):
    try:
        k = ctypes.windll.kernel32
        h = k.OpenProcess(0x1000, False, pid)  # PROCESS_QUERY_LIMITED_INFORMATION
        if not h:
            return ""
        buf = ctypes.create_unicode_buffer(1024)
        sz = wintypes.DWORD(1024)
        ok = k.QueryFullProcessImageNameW(h, 0, buf, ctypes.byref(sz))
        k.CloseHandle(h)
        return buf.value if ok else ""
    except Exception:
        return ""


def _doubao_window():
    """找到豆包桌面版主窗口（标题含「豆包」+ CEF 窗口类 + Doubao.exe 进程）。"""
    if os.name != "nt":
        return 0
    u = ctypes.windll.user32
    found = [0]
    CB = ctypes.WINFUNCTYPE(ctypes.c_bool, wintypes.HWND, wintypes.LPARAM)

    def cb(h, _):
        if not u.IsWindowVisible(h):
            return True
        n = u.GetWindowTextLengthW(h)
        if n <= 0:
            return True
        b = ctypes.create_unicode_buffer(n + 1)
        u.GetWindowTextW(h, b, n + 1)
        c = ctypes.create_unicode_buffer(256)
        u.GetClassNameW(h, c, 256)
        if "豆包" in b.value and c.value == "Chrome_WidgetWin_1":
            pid = wintypes.DWORD()
            u.GetWindowThreadProcessId(h, ctypes.byref(pid))
            if "Doubao.exe" in _win_exe(pid.value):
                found[0] = h
                return False
        return True

    try:
        u.EnumWindows(CB(cb), 0)
    except Exception:
        return 0
    return found[0]


def _doubao_foreground():
    """当前前台窗口是否属于豆包桌面版（用于确认「复制」来自豆包）。"""
    if os.name != "nt":
        return False
    u = ctypes.windll.user32
    fg = u.GetForegroundWindow()
    if not fg:
        return False
    pid = wintypes.DWORD()
    u.GetWindowThreadProcessId(fg, ctypes.byref(pid))
    return "Doubao.exe" in _win_exe(pid.value)


def _focus(h):
    """激活窗口（Alt 技巧绕过前台锁），返回 (原前台句柄, 是否成功)。"""
    u = ctypes.windll.user32
    fg = u.GetForegroundWindow()
    u.keybd_event(0x12, 0, 0, 0)      # Alt down
    u.keybd_event(0x12, 0, 2, 0)      # Alt up
    u.ShowWindow(h, 9)                # SW_RESTORE
    u.SetForegroundWindow(h)
    time.sleep(0.25)
    return fg, u.GetForegroundWindow() == h


def _paste_enter():
    u = ctypes.windll.user32
    UP = 2
    u.keybd_event(0x11, 0, 0, 0)      # Ctrl
    u.keybd_event(0x56, 0, 0, 0)      # V
    u.keybd_event(0x56, 0, UP, 0)
    u.keybd_event(0x11, 0, UP, 0)
    time.sleep(0.18)
    u.keybd_event(0x0D, 0, 0, 0)      # Enter
    u.keybd_event(0x0D, 0, UP, 0)


# ---------------------------------------------------------------- 状态
def status():
    with LOCK:
        d = dict(_state)
    h = _doubao_window()
    d["window_found"] = bool(h)
    d["window_hwnd"] = int(h) if h else 0
    d["waiting_sec"] = int(time.time() - d["sent_at"]) if d["waiting"] and d["sent_at"] else 0
    d.pop("pending_text", None)   # 提示可能含需求正文，不回传前端
    return d


def _note(level, event, summary, **extra):
    if _log:
        try:
            _log(level, event, summary=summary, **extra)
        except Exception:
            pass


# ---------------------------------------------------------------- 出站 / 入站
def prepare(text, task_id="", mode=None):
    """把提示送进豆包桌面版，并进入「等待回答」状态。

    mode: copy=只写剪贴板；send=再激活窗口粘贴回车；None=跟随 auto_send。
    """
    text = (text or "").strip()
    if not text:
        return False, "内容为空"
    global _saved_clip
    h = _doubao_window()
    if not h:
        return False, "未找到豆包桌面版窗口，请先启动豆包客户端"
    before = _clip_get()
    if not _clip_set(text):
        return False, "剪贴板被占用，请稍后重试"
    if _saved_clip is None:
        _saved_clip = before

    mode = mode or ("send" if _state["auto_send"] else "copy")
    sent, warn = False, ""
    if mode == "send":
        fg, ok = _focus(h)
        if ok:
            _paste_enter()
            sent = True
            time.sleep(0.12)
            if fg and fg != h:
                ctypes.windll.user32.SetForegroundWindow(fg)   # 还回先生原来的窗口
        else:
            warn = "无法激活豆包窗口（系统前台锁），内容已在剪贴板，请手动粘贴"
            mode = "copy"

    with LOCK:
        _state.update(waiting=True, pending_text=text, pending_task_id=task_id,
                      sent_at=time.time(), sent=sent, last_mode=mode,
                      last_error=warn, window_found=True)
    _note("INFO", "DESKTOP_SEND", "已把提示送进豆包桌面版（%s）" % mode,
          agent="doubao", result="OK", context={"task_id": task_id, "sent": sent, "chars": len(text)})
    return True, {"mode": mode, "sent": sent, "warning": warn, "waiting": True}


def cancel():
    with LOCK:
        _state["waiting"] = False
        _state["last_error"] = "已取消等待"
    return status()


def ingest(text, task_id=""):
    """手动回灌一段豆包回答（自动捕获的兜底通道）。"""
    text = (text or "").strip()
    if not text:
        return None, "内容为空"
    with LOCK:
        _state["waiting"] = False
        _state["last_reply"] = text
        tid = task_id or _state["pending_task_id"]
    _note("INFO", "DESKTOP_REPLY", "豆包桌面版回答已回灌群聊",
          agent="doubao", result="OK", context={"task_id": tid, "chars": len(text), "source": "manual"})
    msg = _on_reply(text[:2000], tid) if _on_reply else None
    return msg, None


def _capture_loop():
    last_probe = 0.0
    last_doubao_fg = 0.0
    last_clip = None
    while not _STOP.is_set():
        if _STOP.wait(1.0):
            break
        try:
            if _doubao_foreground():
                last_doubao_fg = time.time()
            with LOCK:
                enabled, cap, waiting = _state["enabled"], _state["auto_capture"], _state["waiting"]
                pending, sent_at, tid = _state["pending_text"], _state["sent_at"], _state["pending_task_id"]
            if time.time() - last_probe > 5:
                _state["window_found"] = bool(_doubao_window())
                last_probe = time.time()
            # 每轮采样：只有相对上一轮「发生变化」才算一次新的复制动作，
            # 避免切到豆包窗口时把剪贴板里的旧内容误当成回答。
            cur = _clip_get()
            changed = cur is not None and ((cur != last_clip) if last_clip is not None else (cur != pending))
            if cur is not None:
                last_clip = cur
            if not enabled or not cap:
                continue
            if waiting and time.time() - sent_at > REPLY_TIMEOUT:
                with LOCK:
                    _state["waiting"] = False
                    _state["last_error"] = "等待豆包回答超时，已停止捕获"
                _note("WARN", "DESKTOP_TIMEOUT", "等待豆包桌面版回答超时", agent="doubao", result="TIMEOUT")
                continue
            if not waiting:
                continue
            # 变化发生时豆包窗口须在前台（3 秒宽限），别处复制的内容不回灌
            if time.time() - last_doubao_fg > 3:
                continue
            if not changed or cur is None or not cur.strip() or cur == pending or len(cur.strip()) < 2:
                continue
            with LOCK:
                if not _state["waiting"]:
                    continue
                _state["waiting"] = False
            reply = cur.strip()
            with LOCK:
                _state["last_reply"] = reply
            _note("INFO", "DESKTOP_REPLY", "捕获豆包桌面版回答并回灌群聊",
                  agent="doubao", result="OK", context={"task_id": tid, "chars": len(reply), "source": "clipboard"})
            if _on_reply:
                _on_reply(reply[:2000], tid)
        except Exception as e:
            with LOCK:
                _state["last_error"] = "桥接循环异常：%s" % str(e)[:120]


def start():
    _STOP.clear()
    th = threading.Thread(target=_capture_loop, daemon=True, name="doubao-bridge")
    th.start()
    return th


def stop():
    """停掉桥接线程、退出等待；仅当剪贴板仍是我们写入的提示时还原先生原内容。"""
    global _saved_clip
    with LOCK:
        _state["enabled"] = False
        _state["waiting"] = False
        _state["last_error"] = "服务已停止"
        pend = _state["pending_text"]
        saved = _saved_clip
    _STOP.set()
    if saved is not None and pend and _clip_get() == pend:
        _clip_set(saved or "")
    _saved_clip = None
    _note("INFO", "DESKTOP_STOP", "桥接线程已停止，剪贴板按条件还原", agent="doubao", result="OK")
    return status()
