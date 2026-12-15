/-! Day 11: a one-register program. Part 1: where is item 2026? Part 2: how many integers does it
send to 2026? Spec: `Instr`, `holds`, `Op.apply`, `step`, `run`, `parse`, `Count`, and the type of `count`. -/

inductive Op | add (x : Int) | sub (x : Int)
inductive Cond | always | lt (y : Int) | gt (y : Int)
structure Instr where (op : Op) (cond : Cond)

/-- Whether the condition holds for `acc`. -/
def holds : Cond → Int → Bool
  | .always, _ => true | .lt y, acc => decide (acc < y) | .gt y, acc => decide (acc > y)

/-- `acc + X` or `X - acc`. -/
def Op.apply : Op → Int → Int | .add x, acc => acc + x | .sub x, acc => x - acc

/-- One instruction: the operation, only when the condition holds. -/
def step (acc : Int) (i : Instr) : Int := if holds i.cond acc then i.op.apply acc else acc

/-- Run the instructions top to bottom. -/
def run (prog : List Instr) (acc : Int) : Int := prog.foldl step acc

def parseLine (l : String) : Option Instr :=
  match l.trimAscii.toString.splitOn " " with
  | ["acc", "=", "acc", "+", x] => do some ⟨.add (← x.toInt?), .always⟩
  | ["acc", "=", x, "-", "acc"] => do some ⟨.sub (← x.toInt?), .always⟩
  | ["acc", "=", "acc", "+", x, "if", "acc", c, y] => do
    some ⟨.add (← x.toInt?), ← (if c == "<" then .lt <$> y.toInt? else if c == ">" then .gt <$> y.toInt? else none)⟩
  | ["acc", "=", x, "-", "acc", "if", "acc", c, y] => do
    some ⟨.sub (← x.toInt?), ← (if c == "<" then .lt <$> y.toInt? else if c == ">" then .gt <$> y.toInt? else none)⟩
  | _ => none

def parse (s : String) : List Instr := (s.splitOn "\n").filterMap parseLine

/-- Exactly `n` integers `x` have `f x = v`. -/
def Count (f : Int → Int) (v : Int) (n : Nat) : Prop :=
  ∃ L : List Int, L.Nodup ∧ (∀ x, x ∈ L ↔ f x = v) ∧ L.length = n

theorem Count.unique {f v n m} (h : Count f v n) (h' : Count f v m) : n = m := by
  obtain ⟨L, hL, hm, rfl⟩ := h; obtain ⟨L', hL', hm', rfl⟩ := h'
  exact Nat.le_antisymm (hL.length_le_of_subset fun x hx => (hm' x).2 ((hm x).1 hx))
    (hL'.length_le_of_subset fun x hx => (hm x).2 ((hm' x).1 hx))

/-! Counting: keep, for each interval of values the accumulator can have, how many inputs lead
there. The program only folds and shifts, so few intervals appear. -/

/-- Integers from `lo` to `hi` (no bound when `none`). -/
abbrev Iv := Option Int × Option Int
def inIv (I : Iv) (v : Int) : Bool := I.1.all (· ≤ v) && I.2.all (v ≤ ·)

/-- The values where the condition holds, and where it doesn't. -/
def yes : Cond → Iv | .always => (none, none) | .lt y => (none, some (y - 1)) | .gt y => (some (y + 1), none)
def no : Cond → Iv | .always => (some 1, some 0) | .lt y => (some y, none) | .gt y => (none, some y)

def meet (I J : Iv) : Iv :=
  (match I.1, J.1 with | some a, some b => some (max a b) | a, b => a.or b,
   match I.2, J.2 with | some a, some b => some (min a b) | a, b => a.or b)

theorem in_meet : ∀ I J v, inIv (meet I J) v = (inIv I v && inIv J v)
  | (a, b), (c, d), v => by cases a <;> cases b <;> cases c <;> cases d <;> apply Bool.eq_iff_iff.2 <;> simp [meet, inIv] <;> omega

/-- Undo an operation: the value it came from. -/
def inv : Op → Int → Int | .add x, v => v - x | .sub x, v => x - v

def img : Op → Iv → Iv
  | .add x, (a, b) => (a.map (· + x), b.map (· + x))
  | .sub x, (a, b) => (b.map (x - ·), a.map (x - ·))

theorem in_img (o I v) : inIv (img o I) v = inIv I (inv o v) := by
  generalize hw : inv o v = w; obtain ⟨a, b⟩ := I
  cases o <;> simp only [inv] at hw <;> cases a <;> cases b <;> apply Bool.eq_iff_iff.2 <;> simp [img, inIv] <;> omega

theorem in_yes (c v) : inIv (yes c) v = holds c v ∧ inIv (no c) v = !holds c v := by
  cases c <;> constructor <;> apply Bool.eq_iff_iff.2 <;> simp [yes, no, inIv, holds] <;> omega

def evalS (st : List (Iv × Nat)) (v : Int) : Nat := (st.map fun e => if inIv e.1 v then e.2 else 0).sum

def empty : Iv → Bool | (some a, some b) => b < a | _ => false

/-- Add `m` inputs on interval `I`, merging with an equal interval and dropping empty ones. -/
def addTo : List (Iv × Nat) → Iv × Nat → List (Iv × Nat)
  | [], e => if empty e.1 then [] else [e]
  | f :: st, e => if f.1 = e.1 then (f.1, f.2 + e.2) :: st else f :: addTo st e

theorem eval_addTo (v) : ∀ st e, evalS (addTo st e) v = evalS st v + (if inIv e.1 v then e.2 else 0)
  | [], ((a, b), m) => by unfold addTo; split <;> cases a <;> cases b <;> simp_all [empty, evalS, inIv] <;> omega
  | f :: st, e => by unfold addTo; have := eval_addTo v st e; split <;> simp_all [evalS] <;> split <;> omega

/-- One instruction on one interval: the part where it doesn't fire stays, the rest moves. -/
def ins (i : Instr) (st : List (Iv × Nat)) (e : Iv × Nat) : List (Iv × Nat) :=
  addTo (addTo st (meet e.1 (no i.cond), e.2)) (img i.op (meet e.1 (yes i.cond)), e.2)

def stepS (i : Instr) (st : List (Iv × Nat)) : List (Iv × Nat) := st.foldl (ins i) []

theorem eval_stepS (i v) : ∀ st acc, evalS (st.foldl (ins i) acc) v = evalS acc v +
    ((if holds i.cond v then 0 else evalS st v) + (if holds i.cond (inv i.op v) then evalS st (inv i.op v) else 0))
  | [], acc => by simp [evalS]
  | e :: st, acc => by
    rw [List.foldl_cons, eval_stepS i v st, ins, eval_addTo, eval_addTo]; simp only [evalS, List.map_cons, List.sum_cons, in_img, in_meet, in_yes]
    cases holds i.cond v <;> cases holds i.cond (inv i.op v) <;> cases inIv e.1 v <;> cases inIv e.1 (inv i.op v) <;> simp <;> omega

/-- Inputs reaching `v` after one more instruction: those that reached `v` (if it doesn't fire at
`v`) and those that reached `inv v` (if it fires there). The two kinds never overlap. -/
theorem count_step {F : Int → Int} {i : Instr} {st} (h : ∀ v, Count F v (evalS st v)) (v) :
    Count (fun x => step (F x) i) v (evalS (stepS i st) v) := by
  obtain ⟨A, hA, hAm, hAl⟩ := h v; obtain ⟨B, hB, hBm, hBl⟩ := h (inv i.op v)
  have hop : ∀ a, i.op.apply a = v ↔ a = inv i.op v := fun a => by cases i.op <;> simp [inv, Op.apply] <;> omega
  rw [stepS, eval_stepS, evalS, List.map_nil, List.sum_nil, Nat.zero_add]
  cases h1 : holds i.cond v <;> cases h2 : holds i.cond (inv i.op v)
  · exact ⟨A, hA, fun x => by grind [step], by simp [hAl]⟩
  · exact ⟨A ++ B, List.nodup_append.2 ⟨hA, hB, by grind⟩, fun x => by grind [step], by simp [hAl, hBl]⟩
  · exact ⟨[], by simp, fun x => by grind [step], rfl⟩
  · exact ⟨B, hB, fun x => by grind [step], by simp [hBl]⟩

theorem count_run : ∀ (prog : List Instr) (F : Int → Int) st, (∀ v, Count F v (evalS st v)) →
    ∀ v, Count (fun x => run prog (F x)) v (evalS (prog.foldl (fun st i => stepS i st) st) v)
  | [], _, _, h => h
  | i :: prog, F, st, h => count_run prog (fun x => step (F x) i) (stepS i st) (count_step h)

/-- How many integers the program sends to `t`, with the proof. -/
def count (prog : List Instr) (t : Int) : {n // Count (run prog) t n} :=
  ⟨_, count_run prog id [((none, none), 1)] (fun v => ⟨[v], by simp, by simp [eq_comm], by simp [evalS, inIv]⟩) t⟩

def ex := "acc = acc + 48 if acc < 460\nacc = 1538 - acc\nacc = 2109 - acc if acc > 1055\nacc = acc + 513\nacc = acc + -8 if acc > 1554\nacc = 3937 - acc\nacc = 4773 - acc if acc > 2385\nacc = acc + 1 if acc > 2380\nacc = 4765 - acc if acc < 2382\nacc = acc + -1 if acc < 2384\nacc = 4769 - acc if acc < 2385\nacc = acc + -359"
#guard run (parse ex) 2026 == 3545
#guard (count (parse ex) 2026).1 == 40

def main : IO Unit := do
  let prog := parse (← IO.FS.readFile "day11/11.txt")
  IO.println s!"{run prog 2026} {(count prog 2026).1}"
