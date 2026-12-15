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
  if s.getD x false then s.setIfInBounds (press4 x b) true else s

theorem lt_of_getD {s : Array Bool} {x} (h : s.getD x false = true) : x < s.size := by
  unfold Array.getD at h; split at h <;> simp_all

theorem mark_mono {s x b y} (h : s.getD y false = true) : (mark s x b).getD y false = true := by
  have := lt_of_getD h; unfold mark; split <;> simp_all [Array.getElem_setIfInBounds]

/-- Every number marked in `s` is reachable, there are 10000 cells, and everything marked in `t` stays marked. -/
def Good (buttons : List Button) (t s : Array Bool) : Prop :=
  (∀ x, s.getD x false = true → Reachable4 buttons x) ∧ s.size = 10000 ∧ ∀ y, t.getD y false = true → s.getD y false = true

theorem mark_good {buttons t s x b} (hb : b ∈ buttons) (h : Good buttons t s) : Good buttons t (mark s x b) := by
  refine ⟨fun y hy => ?_, by unfold mark; split <;> simp [h.2.1], fun y hy => mark_mono (h.2.2 y hy)⟩
  by_cases e : press4 x b = y ∧ s.getD x false
  · obtain ⟨bs, hbs, rfl⟩ := h.1 x e.2; exact ⟨bs ++ [b], by grind⟩
  · exact h.1 y (by unfold mark at hy; split at hy <;> simp_all)

theorem foldl_inv {α} {P : Array Bool → Prop} (f : Array Bool → α → Array Bool) :
    ∀ (l : List α) s, (∀ s a, a ∈ l → P s → P (f s a)) → P s → P (l.foldl f s)
  | [], _, _, h => h
  | a :: l, s, hf, h => foldl_inv f l _ (fun s a ha => hf s a (by simp [ha])) (hf s a (by simp) h)

/-- One pass: for each button, press it on every marked number. -/
def sweep (buttons : List Button) (s : Array Bool) : Array Bool :=
  buttons.foldl (fun s b => (List.range 10000).foldl (fun s x => mark s x b) s) s

theorem sweep_good {buttons t s} (h : Good buttons t s) : Good buttons t (sweep buttons s) :=
  foldl_inv _ buttons s (fun _ _ hb h => foldl_inv _ _ _ (fun _ _ _ => mark_good hb) h) h

/-- How many numbers are marked. -/
def count (s : Array Bool) : Nat := (List.range 10000).countP (s.getD · false)

theorem count_lt {s s' : Array Bool} {y} (h : ∀ z, s.getD z false → s'.getD z false) (hy : y < 10000)
    (hq : s'.getD y false) (hp : ¬ s.getD y false) : count s < count s' ∧ count s' ≤ 10000 := by
  have (l : List Nat) : y ∈ l → l.countP (s.getD · false) < l.countP (s'.getD · false) := by
    induction l with
    | nil => simp
    | cons z l ih => have := List.countP_mono_left (l := l) (fun z _ => h z); have := h z; grind
  exact ⟨this _ (List.mem_range.2 hy), List.length_range (n := 10000) ▸ List.countP_le_length⟩

/-- A marked number and a button whose result is not marked yet, if there is one. -/
def violation (buttons : List Button) (s : Array Bool) : Option (Nat × Button) :=
  ((List.range s.size).flatMap fun x => buttons.map (x, ·)).find? fun (x, b) =>
    s.getD x false && !s.getD (press4 x b) false

theorem violation_some {buttons s x b} (hv : violation buttons s = some (x, b)) :
    x < s.size ∧ b ∈ buttons ∧ s.getD x false = true ∧ s.getD (press4 x b) false = false := by
  have h1 := List.find?_some hv; have h2 := List.mem_of_find?_eq_some hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq] at h1 h2
  obtain ⟨x', hx, b', hb, rfl, rfl⟩ := h2; exact ⟨hx, hb, h1⟩

/-- Mark one missing result, then sweep, until none is left; each round marks a new number. -/
def fix (buttons : List Button) (t s : Array Bool) (h : Good buttons t s) :
    {s // Good buttons t s ∧ violation buttons s = none} :=
  match hv : violation buttons s with
  | none => ⟨s, h, hv⟩
  | some (x, b) =>
    have hm := mark_good (x := x) (violation_some hv).2.1 h
    fix buttons t (sweep buttons (mark s x b)) (sweep_good hm)
termination_by 10000 - count s
decreasing_by
  obtain ⟨hx, -, h1, h2⟩ := violation_some hv
  have hp : press4 x b < 10000 := by have := h.2.1; unfold press4; split <;> omega
  have h3 := (sweep_good (t := mark s x b) ⟨hm.1, hm.2.1, fun _ => id⟩).2.2
  have := count_lt (fun z hz => h3 z (mark_mono hz)) hp (h3 _ (by simp [mark, h1, h.2.1, hp])) (by simp [h2])
  omega

/-- The answer, with the proof. -/
def solve2 (buttons : List Button) : {n // SumOf (Reachable4 buttons) n} :=
  let ⟨s, h, hv⟩ := fix buttons #[true] ((Array.replicate 10000 false).setIfInBounds 0 true)
    ⟨fun x h => ⟨[], by simp, by
      simp [Array.getElem?_setIfInBounds, Array.getElem?_replicate] at h ⊢; split at h <;> simp_all; split at h <;> simp_all⟩,
      by simp, fun y _ => by cases y <;> simp_all⟩
  have hc (bs : List Button) : ∀ v, (∀ b ∈ bs, b ∈ buttons) → s.getD v false → s.getD (bs.foldl press4 v) false := by
    induction bs with
    | nil => exact fun _ _ h => h
    | cons b bs ih => intro v hb hm; have := List.find?_eq_none.1 hv (v, b); have := lt_of_getD hm; simp_all [violation]
  ⟨_, _, List.nodup_range.filter _, fun x => by
    simp only [List.mem_filter, List.mem_range]
    exact ⟨fun h' => h.1 x h'.2, fun ⟨bs, hb, e⟩ => by
      have := hc bs 0 hb (h.2.2 0 rfl); rw [e] at this; exact ⟨h.2.1 ▸ lt_of_getD this, this⟩⟩, rfl⟩

#guard [press 0 (.app 3), press 3 (.app 3), press 123 (.mul 11), press 118 (.div 7), press 101 (.repl 1 8),
  press 0 (.repl 0 8), press 123 .oct, press 173 .oct, press 26 .bksp, press 2 .bksp] == [3, 33, 1353, 16, 808, 8, 173, 255, 2, 0]
#guard (solve (parse "[9] [*9] [/2] [1->9] [oct] [bksp]") 3).val == 4268
#guard (solve2 (parse "[9] [*9] [/2] [1->9] [oct] [bksp]")).val == 35332647

def main : IO Unit := do
  let bs := parse (← IO.FS.readFile "day5/5.txt")
  IO.println s!"{(solve bs 3).val} {(solve2 bs).val}"
