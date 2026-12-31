# -*- coding: utf-8 -*-
"""
智慧停車場 (Smart Parking Lot) - 進階版 (資料結構課程)
模擬: 柵門 + Webcam 車牌辨識 (以鍵盤輸入 / 隨機產生模擬)

使用的資料結構 (全部自行實作):
  1. Array            : slots[]  固定車位陣列 (A1~B4 車位編號)
  2. Hash Table       : 車牌 -> (進場時間, 車位), chaining + 負載因子過高自動 rehash
  3. Min-Heap         : (a) 空車位堆積, 永遠分配編號最小的空位
                        (b) 進場時間堆積, 快速找出「停最久」的車
  4. BST (二元搜尋樹) : 依車牌排序, 支援排序列出、前綴搜尋 (輸入 ABC 找出 ABC-xxxx)
  5. Queue            : 車位已滿時的等候佇列 (FIFO)
  6. Linked List      : 已出場歷史紀錄
  7. Stack            : 操作紀錄, 支援「復原上一步」(Undo)
"""
import json
import random
import re
import string
from datetime import datetime, timedelta

# ---------------- 參數設定 ----------------
CAPACITY = 8            # 總車位 (A1~A4, B1~B4)
SLOTS_PER_FLOOR = 4
RATE_PER_HOUR = 30      # 每小時費用
FREE_MINUTES = 15       # 免費分鐘數
DAILY_CAP = 300         # 單日上限
SAVE_FILE = "parking_data.json"
PLATE_PATTERN = re.compile(r"^[A-Z0-9]{2,4}-[A-Z0-9]{2,4}$")


def slot_label(i):
    return "%s%d" % (chr(ord("A") + i // SLOTS_PER_FLOOR), i % SLOTS_PER_FLOOR + 1)


def fmt_duration(minutes):
    return "%d小時%02d分" % (minutes // 60, minutes % 60)


# ---------------- 時鐘 (可快轉) ----------------
class Clock:
    def __init__(self):
        self.offset = timedelta()

    def now(self):
        return datetime.now() + self.offset

    def fast_forward(self, minutes):
        self.offset += timedelta(minutes=minutes)

    def set_time(self, sim_now):
        self.offset = sim_now - datetime.now()


# ---------------- 基本節點 ----------------
class ListNode:
    def __init__(self, data):
        self.data = data
        self.next = None


# ---------------- 1. Hash Table (chaining + rehash) ----------------
class HNode:
    def __init__(self, key, value):
        self.key, self.value, self.next = key, value, None


class HashTable:
    MAX_LOAD = 0.75

    def __init__(self, size=7):
        self.size = size
        self.buckets = [None] * size
        self.count = 0
        self.rehash_count = 0

    def _hash(self, key):
        h = 0
        for ch in key:
            h = (h * 31 + ord(ch)) % self.size
        return h

    def put(self, key, value):
        idx = self._hash(key)
        cur = self.buckets[idx]
        while cur:
            if cur.key == key:
                cur.value = value
                return
            cur = cur.next
        node = HNode(key, value)
        node.next = self.buckets[idx]
        self.buckets[idx] = node
        self.count += 1
        if self.count / self.size > self.MAX_LOAD:
            self._rehash()

    def _rehash(self):
        old = list(self.items())
        self.size = self.size * 2 + 1
        self.buckets = [None] * self.size
        self.count = 0
        self.rehash_count += 1
        for k, v in old:
            self.put(k, v)

    def get(self, key):
        cur = self.buckets[self._hash(key)]
        while cur:
            if cur.key == key:
                return cur.value
            cur = cur.next
        return None

    def remove(self, key):
        idx = self._hash(key)
        cur, prev = self.buckets[idx], None
        while cur:
            if cur.key == key:
                if prev:
                    prev.next = cur.next
                else:
                    self.buckets[idx] = cur.next
                self.count -= 1
                return cur.value
            prev, cur = cur, cur.next
        return None

    def items(self):
        for head in self.buckets:
            cur = head
            while cur:
                yield cur.key, cur.value
                cur = cur.next

    def stats(self):
        longest, used = 0, 0
        for head in self.buckets:
            n, cur = 0, head
            while cur:
                n += 1
                cur = cur.next
            if n:
                used += 1
            longest = max(longest, n)
        return {"size": self.size, "count": self.count,
                "load": self.count / self.size if self.size else 0,
                "used_buckets": used, "longest_chain": longest,
                "rehash": self.rehash_count}


# ---------------- 2. Min-Heap (陣列實作) ----------------
class MinHeap:
    def __init__(self):
        self.a = []

    def __len__(self):
        return len(self.a)

    def push(self, x):
        self.a.append(x)
        self._up(len(self.a) - 1)

    def peek(self):
        return self.a[0] if self.a else None

    def pop(self):
        if not self.a:
            return None
        top = self.a[0]
        last = self.a.pop()
        if self.a:
            self.a[0] = last
            self._down(0)
        return top

    def remove(self, x):
        """刪除指定元素 O(n) 找位置 + O(log n) 調整"""
        for i in range(len(self.a)):
            if self.a[i] == x:
                last = self.a.pop()
                if i < len(self.a):
                    self.a[i] = last
                    self._down(i)
                    self._up(i)
                return True
        return False

    def top_n(self, n):
        """取最小的 n 個 (複製一份堆積後連續 pop, 不破壞原堆積)"""
        tmp = MinHeap()
        tmp.a = list(self.a)
        out = []
        while len(out) < n and len(tmp):
            out.append(tmp.pop())
        return out

    def _up(self, i):
        while i > 0:
            p = (i - 1) // 2
            if self.a[i] < self.a[p]:
                self.a[i], self.a[p] = self.a[p], self.a[i]
                i = p
            else:
                break

    def _down(self, i):
        n = len(self.a)
        while True:
            l, r, s = 2 * i + 1, 2 * i + 2, i
            if l < n and self.a[l] < self.a[s]:
                s = l
            if r < n and self.a[r] < self.a[s]:
                s = r
            if s == i:
                break
            self.a[i], self.a[s] = self.a[s], self.a[i]
            i = s


# ---------------- 3. BST (二元搜尋樹) ----------------
class BSTNode:
    def __init__(self, key):
        self.key = key
        self.left = self.right = None


class BST:
    def __init__(self):
        self.root = None
        self.size = 0

    def insert(self, key):
        if self.root is None:
            self.root = BSTNode(key)
            self.size += 1
            return
        cur = self.root
        while True:
            if key == cur.key:
                return
            if key < cur.key:
                if cur.left is None:
                    cur.left = BSTNode(key)
                    break
                cur = cur.left
            else:
                if cur.right is None:
                    cur.right = BSTNode(key)
                    break
                cur = cur.right
        self.size += 1

    def delete(self, key):
        self.root, deleted = self._delete(self.root, key)
        if deleted:
            self.size -= 1
        return deleted

    def _delete(self, node, key):
        if node is None:
            return None, False
        if key < node.key:
            node.left, d = self._delete(node.left, key)
            return node, d
        if key > node.key:
            node.right, d = self._delete(node.right, key)
            return node, d
        if node.left is None:
            return node.right, True
        if node.right is None:
            return node.left, True
        succ = node.right                 # 兩個子節點: 用右子樹最小值取代
        while succ.left:
            succ = succ.left
        node.key = succ.key
        node.right, _ = self._delete(node.right, succ.key)
        return node, True

    def inorder(self):
        out = []
        self._inorder(self.root, out)
        return out

    def _inorder(self, node, out):
        if node:
            self._inorder(node.left, out)
            out.append(node.key)
            self._inorder(node.right, out)

    def prefix_search(self, prefix):
        out = []
        self._prefix(self.root, prefix, out)
        return out

    def _prefix(self, node, prefix, out):
        if node is None:
            return
        if node.key > prefix:
            self._prefix(node.left, prefix, out)
        if node.key.startswith(prefix):
            out.append(node.key)
        if node.key < prefix or node.key.startswith(prefix):
            self._prefix(node.right, prefix, out)

    def height(self):
        return self._height(self.root)

    def _height(self, node):
        if node is None:
            return 0
        return 1 + max(self._height(node.left), self._height(node.right))


# ---------------- 4. Queue (鏈結串列) ----------------
class Queue:
    def __init__(self):
        self.front = self.rear = None
        self.size = 0

    def enqueue(self, data):
        node = ListNode(data)
        if self.rear:
            self.rear.next = node
        else:
            self.front = node
        self.rear = node
        self.size += 1

    def dequeue(self):
        if not self.front:
            return None
        node = self.front
        self.front = node.next
        if not self.front:
            self.rear = None
        self.size -= 1
        return node.data

    def push_front(self, data):          # 供 Undo 使用: 插回隊伍最前面
        node = ListNode(data)
        node.next = self.front
        self.front = node
        if not self.rear:
            self.rear = node
        self.size += 1

    def remove(self, data):              # 供 Undo 使用: 移除指定元素
        cur, prev = self.front, None
        while cur:
            if cur.data == data:
                if prev:
                    prev.next = cur.next
                else:
                    self.front = cur.next
                if cur is self.rear:
                    self.rear = prev
                self.size -= 1
                return True
            prev, cur = cur, cur.next
        return False

    def contains(self, data):
        cur = self.front
        while cur:
            if cur.data == data:
                return True
            cur = cur.next
        return False

    def to_list(self):
        out, cur = [], self.front
        while cur:
            out.append(cur.data)
            cur = cur.next
        return out


# ---------------- 5. Linked List (歷史紀錄) ----------------
class LinkedList:
    def __init__(self):
        self.head = None
        self.size = 0

    def add_first(self, data):
        node = ListNode(data)
        node.next = self.head
        self.head = node
        self.size += 1

    def remove_first(self):
        if not self.head:
            return None
        node = self.head
        self.head = node.next
        self.size -= 1
        return node.data

    def to_list(self):
        out, cur = [], self.head
        while cur:
            out.append(cur.data)
            cur = cur.next
        return out


# ---------------- 6. Stack (鏈結串列) ----------------
class Stack:
    def __init__(self):
        self.top = None
        self.size = 0

    def push(self, data):
        node = ListNode(data)
        node.next = self.top
        self.top = node
        self.size += 1

    def pop(self):
        if not self.top:
            return None
        node = self.top
        self.top = node.next
        self.size -= 1
        return node.data

    def is_empty(self):
        return self.top is None


# ---------------- 停車場系統 ----------------
class ParkingLot:
    def __init__(self):
        self.clock = Clock()
        self.reset()

    def reset(self):
        self.slots = [None] * CAPACITY           # Array
        self.free_slots = MinHeap()              # Min-Heap: 空車位
        for i in range(CAPACITY):
            self.free_slots.push(i)
        self.parked = HashTable()                # Hash Table
        self.time_heap = MinHeap()               # Min-Heap: 進場時間
        self.tree = BST()                        # BST
        self.waiting = Queue()                   # Queue
        self.history = LinkedList()              # Linked List
        self.undo_stack = Stack()                # Stack
        self.income = 0

    # --- Webcam 模擬 ---
    @staticmethod
    def random_plate():
        letters = "".join(random.choices(string.ascii_uppercase, k=3))
        return "%s-%d" % (letters, random.randint(1000, 9999))

    # --- 計費 ---
    @staticmethod
    def calc_fee(minutes):
        if minutes <= FREE_MINUTES:
            return 0
        days, rem = divmod(minutes, 1440)
        fee = days * DAILY_CAP
        if rem > 0:
            fee += min(((rem + 59) // 60) * RATE_PER_HOUR, DAILY_CAP)
        return fee

    # --- 內部: 停入 / 移出 (同步維護所有資料結構) ---
    def _park(self, plate, entry=None, slot=None):
        t = entry or self.clock.now()
        if slot is None:
            slot = self.free_slots.pop()
        else:
            self.free_slots.remove(slot)
        self.slots[slot] = plate
        self.parked.put(plate, (t, slot))
        self.time_heap.push((t, plate))
        self.tree.insert(plate)
        return t, slot

    def _unpark(self, plate):
        t, slot = self.parked.remove(plate)
        self.slots[slot] = None
        self.free_slots.push(slot)
        self.time_heap.remove((t, plate))
        self.tree.delete(plate)
        return t, slot

    # --- 進場 ---
    def enter(self, plate):
        if not PLATE_PATTERN.match(plate):
            return "[錯誤] 車牌格式不正確: %s (範例 ABC-1234)" % plate
        if self.parked.get(plate):
            return "[拒絕] %s 已在場內" % plate
        if self.waiting.contains(plate):
            return "[拒絕] %s 已在等候佇列中" % plate
        if len(self.free_slots) == 0:
            self.waiting.enqueue(plate)
            self.undo_stack.push(("enter_wait", plate))
            return "[已滿] 車位已滿, %s 加入等候佇列 (第 %d 位)" % (plate, self.waiting.size)
        t, slot = self._park(plate)
        self.undo_stack.push(("enter", plate))
        return "[進場] %s 於 %s 進場, 請停 %s 號車位 | 剩餘車位 %d" % (
            plate, t.strftime("%m-%d %H:%M"), slot_label(slot), len(self.free_slots))

    # --- 出場 ---
    def exit(self, plate):
        rec = self.parked.get(plate)
        if rec is None:
            return "[錯誤] 場內找不到車輛 %s" % plate
        t, slot = self._unpark(plate)
        now = self.clock.now()
        minutes = int((now - t).total_seconds() // 60)
        fee = self.calc_fee(minutes)
        self.income += fee
        self.history.add_first((plate, t, now, minutes, fee, slot))
        msg = "[出場] %s (%s) | 進場 %s 出場 %s | 停車 %s | 費用 NT$%d" % (
            plate, slot_label(slot), t.strftime("%H:%M"), now.strftime("%H:%M"),
            fmt_duration(minutes), fee)
        promoted = None
        nxt = self.waiting.dequeue()
        if nxt:
            _, pslot = self._park(nxt)
            promoted = (nxt, pslot)
            msg += "\n       [遞補] 等候佇列的 %s 進場, 停 %s 號車位" % (nxt, slot_label(pslot))
        self.undo_stack.push(("exit", plate, t, slot, fee, promoted))
        return msg

    # --- 復原 (Stack pop) ---
    def undo(self):
        if self.undo_stack.is_empty():
            return "[復原] 沒有可復原的操作"
        op = self.undo_stack.pop()
        kind = op[0]
        if kind == "enter":
            self._unpark(op[1])
            return "[復原] 已取消 %s 的進場" % op[1]
        if kind == "enter_wait":
            self.waiting.remove(op[1])
            return "[復原] 已將 %s 移出等候佇列" % op[1]
        _, plate, t, slot, fee, promoted = op
        if promoted:
            self._unpark(promoted[0])
            self.waiting.push_front(promoted[0])
        self.history.remove_first()
        self.income -= fee
        self._park(plate, entry=t, slot=slot)
        return "[復原] 已取消 %s 的出場, 回到 %s 號車位 (退回 NT$%d)" % (plate, slot_label(slot), fee)

    # --- 顯示 ---
    def show_slots(self):
        now = self.clock.now()
        print("\n模擬時間 %s | 場內 %d/%d | 剩餘 %d" % (
            now.strftime("%Y-%m-%d %H:%M"), self.parked.count, CAPACITY, len(self.free_slots)))
        for i in range(CAPACITY):
            if i % SLOTS_PER_FLOOR == 0:
                print("  樓層 %s: " % chr(ord("A") + i // SLOTS_PER_FLOOR), end="")
            cell = self.slots[i] or "  ----  "
            print("[%s:%s] " % (slot_label(i), cell), end="")
            if i % SLOTS_PER_FLOOR == SLOTS_PER_FLOOR - 1:
                print()
        print("\n  車位  車牌       進場時間     已停       目前應收")
        for i in range(CAPACITY):
            if self.slots[i]:
                t, _ = self.parked.get(self.slots[i])
                m = int((now - t).total_seconds() // 60)
                print("  %-4s  %-9s  %s  %-9s  NT$%d" % (
                    slot_label(i), self.slots[i], t.strftime("%m-%d %H:%M"),
                    fmt_duration(m), self.calc_fee(m)))
        print("等候佇列: %s" % (self.waiting.to_list() or "(無)"))

    def search(self, keyword):
        now = self.clock.now()
        rec = self.parked.get(keyword)
        if rec:
            t, slot = rec
            m = int((now - t).total_seconds() // 60)
            print("完全符合: %s 在 %s 號車位, 進場 %s, 已停 %s, 目前應收 NT$%d" % (
                keyword, slot_label(slot), t.strftime("%m-%d %H:%M"), fmt_duration(m), self.calc_fee(m)))
        if self.waiting.contains(keyword):
            print("完全符合: %s 在等候佇列中" % keyword)
        found = self.tree.prefix_search(keyword)
        print("前綴搜尋 '%s' (BST): %s" % (keyword, found or "(無)"))

    def show_sorted(self):
        print("\n場內車牌排序 (BST 中序走訪): %s" % (self.tree.inorder() or "(無)"))
        print("BST 節點數 %d, 樹高 %d" % (self.tree.size, self.tree.height()))

    def show_longest(self, n):
        now = self.clock.now()
        items = self.time_heap.top_n(n)
        print("\n停最久的前 %d 台 (Min-Heap):" % n)
        for rank, (t, plate) in enumerate(items, 1):
            m = int((now - t).total_seconds() // 60)
            print("  %d. %s  已停 %s" % (rank, plate, fmt_duration(m)))
        if not items:
            print("  (無)")

    def show_history(self):
        print("\n歷史紀錄 (共 %d 筆, 累計收入 NT$%d)" % (self.history.size, self.income))
        for plate, e, x, m, fee, slot in self.history.to_list():
            print("  %-9s %s  %s -> %s  %-9s NT$%d" % (
                plate, slot_label(slot), e.strftime("%m-%d %H:%M"), x.strftime("%m-%d %H:%M"),
                fmt_duration(m), fee))
        if not self.history.size:
            print("  (無)")

    def show_stats(self):
        records = self.history.to_list()
        print("\n===== 營收統計 =====")
        print("已出場車次: %d | 累計收入: NT$%d" % (len(records), self.income))
        if records:
            total = sum(r[3] for r in records)
            longest = max(records, key=lambda r: r[3])
            richest = max(records, key=lambda r: r[4])
            print("平均停車時間: %s" % fmt_duration(total // len(records)))
            print("停最久: %s (%s)" % (longest[0], fmt_duration(longest[3])))
            print("單筆最高收費: %s (NT$%d)" % (richest[0], richest[4]))
            print("免費車次: %d" % sum(1 for r in records if r[4] == 0))
        print("目前使用率: %d%% (%d/%d), 等候 %d 台" % (
            self.parked.count * 100 // CAPACITY, self.parked.count, CAPACITY, self.waiting.size))

    def show_ds_status(self):
        s = self.parked.stats()
        print("\n===== 資料結構狀態 (報告展示用) =====")
        print("Hash Table : 大小 %d, 資料 %d, 負載因子 %.2f, 使用格數 %d, 最長鏈 %d, rehash %d 次" % (
            s["size"], s["count"], s["load"], s["used_buckets"], s["longest_chain"], s["rehash"]))
        print("BST        : 節點 %d, 樹高 %d" % (self.tree.size, self.tree.height()))
        print("Min-Heap   : 空車位堆 %d 個 (下一個分配 %s), 進場時間堆 %d 個" % (
            len(self.free_slots),
            slot_label(self.free_slots.peek()) if len(self.free_slots) else "無",
            len(self.time_heap)))
        print("Queue      : 等候 %d 台" % self.waiting.size)
        print("LinkedList : 歷史 %d 筆" % self.history.size)
        print("Stack      : 可復原 %d 步" % self.undo_stack.size)

    # --- 存檔 / 讀檔 ---
    def save(self, path=SAVE_FILE):
        data = {
            "sim_now": self.clock.now().isoformat(),
            "income": self.income,
            "parked": [[p, t.isoformat(), s] for p, (t, s) in self.parked.items()],
            "waiting": self.waiting.to_list(),
            "history": [[p, e.isoformat(), x.isoformat(), m, f, s]
                        for p, e, x, m, f, s in self.history.to_list()],
        }
        with open(path, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False, indent=2)
        return "[存檔] 已儲存到 %s" % path

    def load(self, path=SAVE_FILE):
        try:
            with open(path, "r", encoding="utf-8") as f:
                data = json.load(f)
        except (IOError, ValueError):
            return "[讀檔] 找不到存檔或格式錯誤: %s" % path
        self.reset()
        self.clock.set_time(datetime.fromisoformat(data["sim_now"]))
        self.income = data["income"]
        for p, t, s in data["parked"]:
            self._park(p, entry=datetime.fromisoformat(t), slot=s)
        for p in data["waiting"]:
            self.waiting.enqueue(p)
        for p, e, x, m, f, s in reversed(data["history"]):
            self.history.add_first((p, datetime.fromisoformat(e), datetime.fromisoformat(x), m, f, s))
        return "[讀檔] 已從 %s 還原 (場內 %d 台, 等候 %d 台, 歷史 %d 筆)" % (
            path, self.parked.count, self.waiting.size, self.history.size)

    # --- 自動模擬 ---
    def simulate(self, n):
        for _ in range(n):
            self.clock.fast_forward(random.randint(5, 90))
            plates = [p for p, _ in self.parked.items()]
            if plates and random.random() < 0.45:
                print(self.exit(random.choice(plates)))
            else:
                plate = self.random_plate()
                print("Webcam 辨識: %s" % plate)
                print(self.enter(plate))

    def resolve(self, text):
        """輸入可以是車牌或車位編號 (例 A1)"""
        text = text.strip().upper()
        for i in range(CAPACITY):
            if slot_label(i) == text and self.slots[i]:
                return self.slots[i]
        return text


MENU = """
================ 智慧停車場 (進階版) ================
 1. 進場 (輸入車牌)        2. 進場 (隨機車牌)
 3. 出場                    4. 車位圖 / 場內車輛
 5. 搜尋車牌 (含前綴)       6. 車牌排序清單 (BST)
 7. 停最久前 N 名 (Heap)    8. 等候佇列
 9. 歷史紀錄               10. 營收統計
11. 復原上一步 (Stack)     12. 快轉時間
13. 資料結構狀態           14. 存檔      15. 讀檔
16. 自動模擬 (批次隨機進出)  0. 離開
====================================================
請選擇: """


def ask_int(prompt):
    try:
        return int(input(prompt).strip())
    except ValueError:
        print("請輸入整數")
        return None


def main():
    lot = ParkingLot()
    while True:
        c = input(MENU).strip()
        if c == "1":
            print(lot.enter(input("請輸入車牌 (例 ABC-1234): ").strip().upper()))
        elif c == "2":
            plate = lot.random_plate()
            print("Webcam 辨識到車牌: %s" % plate)
            print(lot.enter(plate))
        elif c == "3":
            lot.show_slots()
            print(lot.exit(lot.resolve(input("請輸入出場車牌或車位編號 (例 ABC-1234 或 A1): "))))
        elif c == "4":
            lot.show_slots()
        elif c == "5":
            lot.search(input("請輸入車牌或前幾碼: ").strip().upper())
        elif c == "6":
            lot.show_sorted()
        elif c == "7":
            n = ask_int("要看前幾名? ")
            if n:
                lot.show_longest(n)
        elif c == "8":
            print("等候佇列 (前 -> 後): %s" % (lot.waiting.to_list() or "(無)"))
        elif c == "9":
            lot.show_history()
        elif c == "10":
            lot.show_stats()
        elif c == "11":
            print(lot.undo())
        elif c == "12":
            print("1. 30 分鐘  2. 1 小時  3. 3 小時  4. 1 天  5. 自己輸入分鐘")
            sub = input("請選擇: ").strip()
            presets = {"1": 30, "2": 60, "3": 180, "4": 1440}
            m = presets.get(sub)
            if sub == "5":
                m = ask_int("快轉幾分鐘? ")
            if m:
                lot.clock.fast_forward(m)
                print("已快轉 %d 分鐘, 目前模擬時間 %s" % (m, lot.clock.now().strftime("%Y-%m-%d %H:%M")))
        elif c == "13":
            lot.show_ds_status()
        elif c == "14":
            print(lot.save())
        elif c == "15":
            print(lot.load())
        elif c == "16":
            n = ask_int("要模擬幾個事件? ")
            if n:
                lot.simulate(n)
        elif c == "0":
            print("系統結束")
            break
        else:
            print("無效選項")


if __name__ == "__main__":
    main()
