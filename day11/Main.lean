/-! Day 11: a one-register program. Part 1: where is item 2026? Part 2: how many integers does it
send to 2026? Spec: `Instr`, `step`, `run`, `parse`, `Count`, and the type of `count`. -/

inductive Op | add (x : Int) | sub (x : Int)
inductive Cond | always | lt (y : Int) | gt (y : Int)
structure Instr where (op : Op) (cond : Cond)

/-- One instruction: `acc + X` or `X - acc`, only when the condition holds. -/
def step (acc : Int) (i : Instr) : Int :=
  let ok := match i.cond with | .always => true | .lt y => decide (acc < y) | .gt y => decide (acc > y)
  if ok then (match i.op with | .add x => acc + x | .sub x => x - acc) else acc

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

def holds : Cond → Int → Bool
  | .always, _ => true | .lt y, a => decide (a < y) | .gt y, a => decide (a > y)

theorem step_eq (a : Int) (i : Instr) : step a i = if holds i.cond a then (match i.op with | .add x => a + x | .sub x => x - a) else a := by
  unfold step; cases i.cond <;> rfl

/-- The values where the condition holds, and where it doesn't. -/
def yes : Cond → Iv | .always => (none, none) | .lt y => (none, some (y - 1)) | .gt y => (some (y + 1), none)
def no : Cond → List Iv | .always => [] | .lt y => [(some y, none)] | .gt y => [(none, some y)]

def meet (I J : Iv) : Iv :=
  (match I.1, J.1 with | some a, some b => some (max a b) | a, b => a.or b,
   match I.2, J.2 with | some a, some b => some (min a b) | a, b => a.or b)

theorem in_meet (I J v) : inIv (meet I J) v = (inIv I v && inIv J v) := by
  obtain ⟨a, b⟩ := I; obtain ⟨c, d⟩ := J
  cases a <;> cases b <;> cases c <;> cases d <;> apply Bool.eq_iff_iff.2 <;> simp [meet, inIv, Int.max_le, Int.le_min] <;> omega

/-- Undo an operation: the value it came from. -/
def inv : Op → Int → Int | .add x, v => v - x | .sub x, v => x - v

def img : Op → Iv → Iv
  | .add x, (a, b) => (a.map (· + x), b.map (· + x))
  | .sub x, (a, b) => (b.map (x - ·), a.map (x - ·))

theorem in_img (o I v) : inIv (img o I) v = inIv I (inv o v) := by
  generalize hw : inv o v = w; obtain ⟨a, b⟩ := I
  cases o <;> simp only [inv] at hw <;> cases a <;> cases b <;> apply Bool.eq_iff_iff.2 <;> simp [img, inIv] <;> omega

theorem in_yes (c v) : inIv (yes c) v = holds c v := by cases c <;> apply Bool.eq_iff_iff.2 <;> simp [yes, inIv, holds] <;> omega

def evalS (st : List (Iv × Nat)) (v : Int) : Nat := (st.map fun e => if inIv e.1 v then e.2 else 0).sum

def empty : Iv → Bool | (some a, some b) => b < a | _ => false

/-- Add `m` inputs on interval `I`, merging with an equal interval and dropping empty ones. -/
def addTo : List (Iv × Nat) → Iv × Nat → List (Iv × Nat)
  | [], e => if empty e.1 then [] else [e]
  | f :: st, e => if f.1 = e.1 then (f.1, f.2 + e.2) :: st else f :: addTo st e

theorem eval_addTo (v) : ∀ st e, evalS (addTo st e) v = evalS st v + (if inIv e.1 v then e.2 else 0)
  | [], ((a, b), m) => by
    unfold addTo; split
    · rename_i h; cases a <;> cases b <;> simp_all [empty, evalS, inIv]; omega
    · simp [evalS]
  | f :: st, e => by
    unfold addTo; split
    · rename_i h; simp only [evalS, List.map_cons, List.sum_cons, h]; split <;> omega
    · have := eval_addTo v st e; simp only [evalS, List.map_cons, List.sum_cons] at *; omega

def stepS (i : Instr) (st : List (Iv × Nat)) : List (Iv × Nat) :=
  (st.flatMap fun e => (no i.cond).map (fun J => (meet e.1 J, e.2)) ++ [(img i.op (meet e.1 (yes i.cond)), e.2)]).foldl addTo []

theorem eval_foldl (v) : ∀ (l acc : List (Iv × Nat)), evalS (l.foldl addTo acc) v = evalS acc v + evalS l v
  | [], acc => by simp [evalS]
  | e :: l, acc => by rw [List.foldl_cons, eval_foldl v l, eval_addTo]; simp only [evalS, List.map_cons, List.sum_cons]; omega

theorem eval_stepS (i v st) : evalS (stepS i st) v =
    (if holds i.cond v then 0 else evalS st v) + (if holds i.cond (inv i.op v) then evalS st (inv i.op v) else 0) := by
  rw [stepS, eval_foldl]; simp only [evalS, List.map_nil, List.sum_nil, Nat.zero_add]
  induction st with
  | nil => simp
  | cons e st ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]
    have hn : ((no i.cond).map (fun J => (meet e.1 J, e.2)) |>.map fun e => if inIv e.1 v then e.2 else 0).sum =
        if holds i.cond v then 0 else if inIv e.1 v then e.2 else 0 := by
      cases i.cond with
      | always => simp [no, holds]
      | lt y | gt y =>
        simp only [no, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, in_meet, holds]
        cases inIv e.1 v <;> simp [inIv] <;> split <;> split <;> omega
    rw [hn, in_img, in_meet, in_yes]
    cases holds i.cond v <;> cases holds i.cond (inv i.op v) <;> cases inIv e.1 v <;> cases inIv e.1 (inv i.op v) <;> simp <;> omega

/-- Inputs reaching `v` after one more instruction: those that reached `v` (if it doesn't fire at
`v`) and those that reached `inv v` (if it fires there). The two kinds never overlap. -/
theorem count_step {F : Int → Int} {i : Instr} {st} (h : ∀ v, Count F v (evalS st v)) (v) :
    Count (fun x => step (F x) i) v (evalS (stepS i st) v) := by
  obtain ⟨A, hA, hAm, hAl⟩ := h v; obtain ⟨B, hB, hBm, hBl⟩ := h (inv i.op v)
  have hop : ∀ a, (match i.op with | .add x => a + x | .sub x => x - a) = v ↔ a = inv i.op v := fun a => by
    cases i.op <;> simp [inv] <;> omega
  have mi : ∀ (c : Bool) (L : List Int) x, x ∈ (if c then [] else L) ↔ c = false ∧ x ∈ L := by intro c L; cases c <;> simp
  have mi' : ∀ (c : Bool) (L : List Int) x, x ∈ (if c then L else []) ↔ c = true ∧ x ∈ L := by intro c L; cases c <;> simp
  refine ⟨(if holds i.cond v then [] else A) ++ (if holds i.cond (inv i.op v) then B else []), ?_, fun x => ?_, ?_⟩
  · refine List.nodup_append.2 ⟨by cases holds i.cond v <;> simp [hA], by cases holds i.cond (inv i.op v) <;> simp [hB],
      fun a ha b hb e => ?_⟩
    subst e; rw [mi] at ha; rw [mi'] at hb
    have e2 := (hAm a).1 ha.2 ▸ (hBm a).1 hb.2; have := hb.1; rw [← e2, ha.1] at this; cases this
  · show _ ↔ step (F x) i = v
    rw [List.mem_append, mi, mi', hAm, hBm, step_eq]; generalize F x = a
    cases hh : holds i.cond a
    · simp only [Bool.false_eq_true, ↓reduceIte]; constructor
      · rintro (⟨_, e⟩ | ⟨h1, rfl⟩); exact e; rw [hh] at h1; cases h1
      · rintro rfl; exact .inl ⟨hh, rfl⟩
    · simp only [↓reduceIte, hop]; constructor
      · rintro (⟨h1, rfl⟩ | ⟨_, e⟩); rw [hh] at h1; cases h1; exact e
      · rintro rfl; exact .inr ⟨hh, rfl⟩
  · rw [eval_stepS, List.length_append]
    cases holds i.cond v <;> cases holds i.cond (inv i.op v) <;> simp [hAl, hBl]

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
