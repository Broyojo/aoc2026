import Aoc
open Aoc

/-! Day 5: the sum of every number a fancy microwave can show, starting at 0: after at most 3 presses
(part 1), or after any number with a four-digit screen (part 2).
Spec: `Button`, `parse`, `press`, `Reachable`, `press4`, `Reachable4`, `SumOf`, and the types of `solve`, `solve2`. -/

inductive Button | app (a : Nat) | mul (a : Nat) | div (a : Nat) | repl (a b : Nat) | oct | bksp

/-- `[A]`, `[*A]`, `[/A]`, `[A->B]`, `[oct]`, `[bksp]`, separated by spaces. -/
def parse (s : String) : List Button := ((s.replace "\n" " ").splitOn " ").filterMap fun w =>
  let t := (w.replace "[" "").replace "]" ""
  let r := String.ofList t.toList.tail
  if t == "oct" then some .oct else if t == "bksp" then some .bksp
  else if t.startsWith "*" then r.toNat?.map .mul
  else if t.startsWith "/" then r.toNat?.map .div
  else match t.splitOn "->" with
    | [a, b] => do some (.repl (← a.toNat?) (← b.toNat?))
    | _ => t.toNat?.map .app

/-- What the screen shows after pressing `b` while it shows `v` (as decimal digits). -/
def press (v : Nat) : Button → Nat
  | .app a => if v = 0 then a else (toString v ++ toString a).toNat!
  | .mul a => v * a
  | .div a => v / a
  | .repl a b => ((toString v).replace (toString a) (toString b)).toNat!
  | .oct => (String.ofList (Nat.toDigits 8 v)).toNat!
  | .bksp => v / 10

/-- `n` shows after pressing at most `k` of the `buttons` in some order, starting from `v`. -/
def Reachable (buttons : List Button) (k v n : Nat) : Prop :=
  ∃ bs : List Button, bs.length ≤ k ∧ (∀ b ∈ bs, b ∈ buttons) ∧ bs.foldl press v = n

/-- `n` is the sum of all numbers with `P`, each counted once. -/
def SumOf (P : Nat → Prop) (n : Nat) : Prop := ∃ L : List Nat, L.Nodup ∧ (∀ x, x ∈ L ↔ P x) ∧ L.sum = n

theorem SumOf.unique {P n m} (h : SumOf P n) (h' : SumOf P m) : n = m := by
  obtain ⟨L, d, i, rfl⟩ := h; obtain ⟨L', d', i', rfl⟩ := h'
  exact ((List.perm_ext_iff_of_nodup d d').2 fun x => (i x).trans (i' x).symm).sum_nat

/-! The algorithm: list every result, then drop repeats. -/

def reach (buttons : List Button) : Nat → Nat → List Nat
  | 0, v => [v]
  | k + 1, v => v :: buttons.flatMap fun b => reach buttons k (press v b)

theorem mem_reach (buttons : List Button) : ∀ k v n, n ∈ reach buttons k v ↔ Reachable buttons k v n
  | 0, v, n => by simp [reach, Reachable, eq_comm]
  | k + 1, v, n => by
    simp only [reach, List.mem_cons, List.mem_flatMap, mem_reach buttons k, Reachable]
    constructor
    · rintro (rfl | ⟨b, hb, bs, hl, hbs, rfl⟩) <;> first | exact ⟨b :: bs, by grind⟩ | exact ⟨[], by simp⟩
    · rintro ⟨_ | ⟨b, bs⟩, hl, hbs, rfl⟩ <;> grind

/-- The answer, with the proof. -/
def solve (buttons : List Button) (k : Nat) : {n // SumOf (Reachable buttons k 0) n} :=
  ⟨_, _, (dedup_spec _).1, fun x => ((dedup_spec _).2 x).trans (mem_reach buttons k 0 x), rfl⟩

/-! Part 2 -/

/-- A press that would show more than four digits does nothing. -/
def press4 (v : Nat) (b : Button) : Nat := if press v b < 10000 then press v b else v

/-- `n` shows after pressing some of the `buttons` (any number of times, in some order), from 0. -/
def Reachable4 (buttons : List Button) (n : Nat) : Prop :=
  ∃ bs : List Button, (∀ b ∈ bs, b ∈ buttons) ∧ bs.foldl press4 0 = n

def mark (s : Array Bool) (x : Nat) (b : Button) : Array Bool :=
  if s[x]? = some true then s.setIfInBounds (press4 x b) true else s

/-- Every number marked in `s` is reachable, 0 is marked, there are 10000 cells, and at least `c` are marked. -/
def Good (buttons : List Button) (c : Nat) (s : Array Bool) : Prop :=
  (∀ x, s[x]? = some true → Reachable4 buttons x) ∧ s[0]? = some true ∧ s.size = 10000 ∧ c ≤ s.count true

theorem mark_good {buttons c s x b} (hb : b ∈ buttons) (h : Good buttons c s) : Good buttons c (mark s x b) := by
  unfold mark; split; case isFalse => exact h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun y hy => if e : press4 x b = y then ?_ else h1 y (by grind), by grind, by grind, by grind [Array.setIfInBounds]⟩
  obtain ⟨bs, hbs, rfl⟩ := h1 x ‹_›; exact ⟨bs ++ [b], by grind⟩

/-- One pass: for each button, press it on every marked number. -/
def sweep (buttons : List Button) (s : Array Bool) : Array Bool :=
  buttons.foldl (fun s b => (List.range 10000).foldl (fun s x => mark s x b) s) s

theorem sweep_good {buttons c s} (h : Good buttons c s) : Good buttons c (sweep buttons s) :=
  List.foldlRecOn _ _ h fun _ h _ hb => List.foldlRecOn _ _ h fun _ h _ _ => mark_good hb h

/-- A marked number and a button whose result is not marked yet, if there is one. -/
def violation (buttons : List Button) (s : Array Bool) : Option (Nat × Button) :=
  ((List.range s.size).flatMap fun x => buttons.map (x, ·)).find? fun (x, b) =>
    s[x]? == some true && s[press4 x b]? != some true

theorem step_good {buttons c s x b} (hv : violation buttons s = some (x, b)) (h : Good buttons c s) :
    Good buttons (s.count true + 1) (mark s x b) := by
  have hf := List.find?_some hv; have hm := List.mem_of_find?_eq_some hv; simp at hm hf
  have := h.2.2.1; have := mark_good (x := x) hm.2 h
  exact ⟨this.1, this.2.1, this.2.2.1, by grind [mark, press4, Array.setIfInBounds]⟩

/-- Mark one missing result, then sweep, until none is left; each round marks a new number. -/
def fix (buttons : List Button) (c : Nat) (s : Array Bool) (h : Good buttons c s) :
    {s // Good buttons 0 s ∧ violation buttons s = none} :=
  match hv : violation buttons s with
  | none => ⟨s, ⟨h.1, h.2.1, h.2.2.1, Nat.zero_le _⟩, hv⟩
  | some (x, b) => fix buttons _ (sweep buttons (mark s x b)) (sweep_good (step_good hv h))
termination_by 10000 - s.count true
decreasing_by have := h.2.2.1; have := sweep_good (step_good hv h); grind [Array.count_le_size, Good]

/-- The answer, with the proof. -/
def solve2 (buttons : List Button) : {n // SumOf (Reachable4 buttons) n} :=
  let ⟨s, ⟨h1, h2, h3, _⟩, hv⟩ := fix buttons 0 ((Array.replicate 10000 false).set 0 true (by simp))
    ⟨fun x h => ⟨[], by grind, by simp [Array.getElem?_set, Array.getElem?_replicate] at h; grind⟩, by simp, by simp, by simp⟩
  have hc v b (hb : b ∈ buttons) (hm : s[v]? = some true) : s[press4 v b]? = some true := by
    have := List.find?_eq_none.1 hv (v, b); simp_all [violation]; grind
  ⟨_, (List.range 10000).filter (s[·]? == some true), List.nodup_range.filter _, fun x => by
    simp only [List.mem_filter, List.mem_range]
    exact ⟨fun h' => h1 x (by simpa using h'.2), fun ⟨bs, hb, e⟩ => by
      have := List.foldlRecOn (motive := (s[·]? = some true)) bs press4 h2 fun v hm b h => hc v b (hb b h) hm; grind⟩, rfl⟩

#guard [press 0 (.app 3), press 3 (.app 3), press 123 (.mul 11), press 118 (.div 7), press 101 (.repl 1 8),
  press 0 (.repl 0 8), press 123 .oct, press 173 .oct, press 26 .bksp, press 2 .bksp] == [3, 33, 1353, 16, 808, 8, 173, 255, 2, 0]
#guard (solve (parse "[9] [*9] [/2] [1->9] [oct] [bksp]") 3).val == 4268
#guard (solve2 (parse "[9] [*9] [/2] [1->9] [oct] [bksp]")).val == 35332647

def main : IO Unit := do
  let bs := parse (← IO.FS.readFile "day5/5.txt")
  IO.println s!"{(solve bs 3).val} {(solve2 bs).val}"
