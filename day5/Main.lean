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

theorem sum_perm {l₁ l₂ : List Nat} (p : l₁.Perm l₂) : l₁.sum = l₂.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem SumOf.unique {P n m} (h : SumOf P n) (h' : SumOf P m) : n = m := by
  obtain ⟨L, d, i, rfl⟩ := h; obtain ⟨L', d', i', rfl⟩ := h'
  exact sum_perm ((List.perm_ext_iff_of_nodup d d').2 fun x => (i x).trans (i' x).symm)

/-! The algorithm: list every result, then drop repeats. -/

def reach (buttons : List Button) : Nat → Nat → List Nat
  | 0, v => [v]
  | k + 1, v => v :: buttons.flatMap fun b => reach buttons k (press v b)

theorem mem_reach (buttons : List Button) : ∀ k v n, n ∈ reach buttons k v ↔ Reachable buttons k v n
  | 0, v, n => by simp [reach, Reachable, eq_comm]
  | k + 1, v, n => by
    simp only [reach, List.mem_cons, List.mem_flatMap, mem_reach buttons k, Reachable]
    constructor
    · rintro (rfl | ⟨b, hb, bs, hl, hbs, rfl⟩)
      · exact ⟨[], by simp, by simp, rfl⟩
      · exact ⟨b :: bs, by simp; omega, by simp; exact ⟨hb, hbs⟩, rfl⟩
    · rintro ⟨_ | ⟨b, bs⟩, hl, hbs, rfl⟩
      · exact .inl rfl
      · exact .inr ⟨b, hbs b (by simp), bs, by simp at hl; omega, fun x hx => hbs x (by simp [hx]), rfl⟩

def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => if x ∈ dedup xs then dedup xs else x :: dedup xs

theorem dedup_spec : ∀ l : List Nat, (dedup l).Nodup ∧ ∀ x, x ∈ dedup l ↔ x ∈ l
  | [] => by simp [dedup]
  | x :: xs => by have := dedup_spec xs; unfold dedup; split <;> grind

/-- The answer, with the proof. -/
def solve (buttons : List Button) (k : Nat) : {n // SumOf (Reachable buttons k 0) n} :=
  ⟨_, _, (dedup_spec _).1, fun x => ((dedup_spec _).2 x).trans (mem_reach buttons k 0 x), rfl⟩

/-! Part 2 -/

/-- A press that would show more than four digits does nothing. -/
def press4 (v : Nat) (b : Button) : Nat := if press v b < 10000 then press v b else v

/-- `n` shows after pressing some of the `buttons` (any number of times, in some order), from 0. -/
def Reachable4 (buttons : List Button) (n : Nat) : Prop :=
  ∃ bs : List Button, (∀ b ∈ bs, b ∈ buttons) ∧ bs.foldl press4 0 = n

/-- Every marked number is reachable. -/
def Sound (buttons : List Button) (s : Array Bool) : Prop := ∀ x, s.getD x false = true → Reachable4 buttons x

/-- Pressing any button on a marked number gives a marked number. -/
abbrev Closed (buttons : List Button) (s : Array Bool) : Prop :=
  ∀ x < s.size, s.getD x false = true → ∀ b ∈ buttons, s.getD (press4 x b) false = true

def mark (s : Array Bool) (x : Nat) (b : Button) : Array Bool :=
  if s.getD x false then s.setIfInBounds (press4 x b) true else s

theorem mark_inv {buttons s x b} (hb : b ∈ buttons) (h : Sound buttons s) : Sound buttons (mark s x b) := by
  intro y hy
  unfold mark at hy; split at hy
  · by_cases e : press4 x b = y
    · obtain ⟨bs, hbs, rfl⟩ := h x ‹_›
      exact ⟨bs ++ [b], by simp; grind, by simp [← e]⟩
    · exact h y (by simpa [Array.getElem?_setIfInBounds, e] using hy)
  · exact h y hy

theorem foldl_inv {α} {P : Array Bool → Prop} (f : Array Bool → α → Array Bool) :
    ∀ (l : List α) s, (∀ s a, a ∈ l → P s → P (f s a)) → P s → P (l.foldl f s)
  | [], _, _, h => h
  | a :: l, s, hf, h => foldl_inv f l _ (fun s a ha => hf s a (by simp [ha])) (hf s a (by simp) h)

theorem lt_of_getD {s : Array Bool} {x} (h : s.getD x false = true) : x < s.size := by
  unfold Array.getD at h; split at h <;> simp_all

theorem mark_mono {s x b y} (h : s.getD y false = true) : (mark s x b).getD y false = true := by
  unfold mark; split
  · by_cases e : press4 x b = y
    · subst e; simp [lt_of_getD h]
    · simp_all
  · exact h

/-- Marked numbers are reachable, there are 10000 cells, and 0 is marked. -/
def Good (buttons : List Button) (s : Array Bool) : Prop :=
  Sound buttons s ∧ s.size = 10000 ∧ s.getD 0 false = true

theorem mark_good {buttons s x b} (hb : b ∈ buttons) (h : Good buttons s) : Good buttons (mark s x b) :=
  ⟨mark_inv hb h.1, by unfold mark; split <;> simp [h.2.1], mark_mono h.2.2⟩

/-- One pass: for each button, press it on every marked number. -/
def sweep (buttons : List Button) (s : Array Bool) : Array Bool :=
  buttons.foldl (fun s b => (List.range 10000).foldl (fun s x => mark s x b) s) s

theorem sweep_good {buttons s} (h : Good buttons s) : Good buttons (sweep buttons s) :=
  foldl_inv _ buttons s (fun _ _ hb h => foldl_inv _ _ _ (fun _ _ _ => mark_good hb) h) h

/-- How many numbers are marked. -/
def count (s : Array Bool) : Nat := (List.range 10000).countP (s.getD · false)

theorem countP_lt {p q : Nat → Bool} : ∀ {l : List Nat} {y}, (∀ z, p z → q z) → y ∈ l → q y → ¬ p y →
    l.countP p < l.countP q
  | z :: l, y, h, hy, hq, hp => by
    have := List.countP_mono_left (l := l) (fun z _ => h z)
    have := h z; simp only [List.countP_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · grind
    · have := countP_lt h hy hq hp; grind

/-- A marked number and a button whose result is not marked yet, if there is one. -/
def violation (buttons : List Button) (s : Array Bool) : Option (Nat × Button) :=
  ((List.range 10000).flatMap fun x => buttons.map (x, ·)).find? fun (x, b) =>
    s.getD x false && !s.getD (press4 x b) false

theorem press4_lt {x b} (h : x < 10000) : press4 x b < 10000 := by unfold press4; split <;> omega

theorem violation_some {buttons s x b} (hv : violation buttons s = some (x, b)) :
    x < 10000 ∧ b ∈ buttons ∧ s.getD x false = true ∧ s.getD (press4 x b) false = false := by
  have h1 := List.find?_some hv; have h2 := List.mem_of_find?_eq_some hv
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.mem_flatMap, List.mem_range, List.mem_map,
    Prod.mk.injEq] at h1 h2
  obtain ⟨x', hx, b', hb, rfl, rfl⟩ := h2
  exact ⟨hx, hb, h1⟩

theorem mark_progress {buttons s x b} (hz : s.size = 10000) (hv : violation buttons s = some (x, b)) :
    count s < count (mark s x b) := by
  obtain ⟨hx, -, h1, h2⟩ := violation_some hv
  refine countP_lt (y := press4 x b) (fun z hz => mark_mono hz) (List.mem_range.2 (press4_lt hx)) ?_
    (by simpa using h2)
  simp [mark, h1, hz, press4_lt hx]

theorem closed_of_none {buttons s} (hz : s.size = 10000) (hv : violation buttons s = none) : Closed buttons s :=
  fun x hx hm b hb => by
    have := List.find?_eq_none.1 hv (x, b) (by simp only [List.mem_flatMap, List.mem_range, List.mem_map]; exact ⟨x, hz ▸ hx, b, hb, rfl⟩)
    simp_all

theorem count_le (s : Array Bool) : count s ≤ 10000 := by
  simpa [count] using List.countP_le_length (p := (s.getD · false)) (l := List.range 10000)

/-- Sweep while that marks something new; then mark one missing result at a time until none is left.
Every round marks a new number, so `fuel` (at least the number still unmarked) never runs out. -/
def fix (buttons : List Button) : (fuel : Nat) → (s : Array Bool) → Good buttons s → 10000 - count s ≤ fuel →
    {s // Sound buttons s ∧ Closed buttons s ∧ s.getD 0 false = true}
  | fuel, s, h, hf => if hc : count s < count (sweep buttons s) then
      match fuel with
      | 0 => absurd hf (by have := count_le (sweep buttons s); omega)
      | f + 1 => fix buttons f (sweep buttons s) (sweep_good h) (by have := count_le (sweep buttons s); omega)
    else match hv : violation buttons s with
    | none => ⟨s, h.1, closed_of_none h.2.1 hv, h.2.2⟩
    | some (x, b) => match fuel with
      | 0 => absurd hf (by have := mark_progress h.2.1 hv; have := count_le (mark s x b); omega)
      | f + 1 => fix buttons f (mark s x b) (mark_good (violation_some hv).2.1 h)
          (by have := mark_progress h.2.1 hv; have := count_le (mark s x b); omega)

theorem closed_foldl {buttons s} (hc : Closed buttons s) :
    ∀ (bs : List Button) v, (∀ b ∈ bs, b ∈ buttons) → s.getD v false = true → s.getD (bs.foldl press4 v) false = true
  | [], _, _, h => h
  | b :: bs, v, hb, h => closed_foldl hc bs _ (fun x hx => hb x (by simp [hx])) (hc v (lt_of_getD h) h b (hb b (by simp)))

def start : Array Bool := (Array.replicate 10000 false).setIfInBounds 0 true

theorem start_good (buttons) : Good buttons start := ⟨fun x h => ⟨[], by simp, by
  by_cases e : x = 0
  · simp [e]
  · simp [start, Array.getElem?_replicate, Ne.symm e] at h; split at h <;> simp at h⟩, by simp [start], by simp [start]⟩

/-- The answer, with the proof. -/
def solve2 (buttons : List Button) : {n // SumOf (Reachable4 buttons) n} :=
  let ⟨s, hi, hc, h0⟩ := fix buttons 10000 start (start_good buttons) (Nat.sub_le _ _)
  ⟨_, _, List.nodup_range.filter _, fun x => by
    simp only [List.mem_filter, List.mem_range]
    exact ⟨fun h => hi x h.2, fun ⟨bs, hb, e⟩ => by
      have := closed_foldl hc bs 0 hb h0; rw [e] at this; exact ⟨lt_of_getD this, this⟩⟩, rfl⟩

#guard [press 0 (.app 3), press 3 (.app 3), press 123 (.mul 11), press 118 (.div 7), press 101 (.repl 1 8),
  press 0 (.repl 0 8), press 123 .oct, press 173 .oct, press 26 .bksp, press 2 .bksp] == [3, 33, 1353, 16, 808, 8, 173, 255, 2, 0]
#guard (solve (parse "[9] [*9] [/2] [1->9] [oct] [bksp]") 3).val == 4268
#guard (solve2 (parse "[9] [*9] [/2] [1->9] [oct] [bksp]")).val == 35332647

def main : IO Unit := do
  let bs := parse (← IO.FS.readFile "day5/5.txt")
  IO.println s!"{(solve bs 3).val} {(solve2 bs).val}"
