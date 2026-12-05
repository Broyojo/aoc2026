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

/-- One pass: for each button, press it on every marked number. -/
def sweep (buttons : List Button) (s : Array Bool) : Array Bool :=
  buttons.foldl (fun s b => (List.range 10000).foldl (fun s x => mark s x b) s) s

theorem sweep_inv {buttons s} (h : Sound buttons s) : Sound buttons (sweep buttons s) :=
  foldl_inv _ buttons s (fun _ _ hb h => foldl_inv _ _ _ (fun _ _ _ => mark_inv hb) h) h

/-- Sweep until closed (or out of fuel). -/
def fix (buttons : List Button) : Nat → (s : Array Bool) → Sound buttons s →
    Option {s // Sound buttons s ∧ Closed buttons s ∧ s.getD 0 false = true}
  | fuel, s, h => if hc : Closed buttons s ∧ s.getD 0 false = true then some ⟨s, h, hc⟩ else
      match fuel with
      | 0 => none
      | f + 1 => fix buttons f (sweep buttons s) (sweep_inv h)

theorem lt_of_getD {s : Array Bool} {x} (h : s.getD x false = true) : x < s.size := by
  unfold Array.getD at h; split at h <;> simp_all

theorem closed_foldl {buttons s} (hc : Closed buttons s) :
    ∀ (bs : List Button) v, (∀ b ∈ bs, b ∈ buttons) → s.getD v false = true → s.getD (bs.foldl press4 v) false = true
  | [], _, _, h => h
  | b :: bs, v, hb, h => closed_foldl hc bs _ (fun x hx => hb x (by simp [hx])) (hc v (lt_of_getD h) h b (hb b (by simp)))

def start : Array Bool := (Array.replicate 10000 false).setIfInBounds 0 true

theorem start_inv (buttons) : Sound buttons start := fun x h => ⟨[], by simp, by
  by_cases e : x = 0
  · simp [e]
  · simp [start, Array.getElem?_replicate, Ne.symm e] at h; split at h <;> simp at h⟩

/-- The answer (if the sweeps close up in time), with the proof. -/
def solve2 (buttons : List Button) : Option {n // SumOf (Reachable4 buttons) n} :=
  (fix buttons 10000 start (start_inv buttons)).map fun ⟨s, hi, hc, h0⟩ =>
    ⟨_, _, List.nodup_range.filter _, fun x => by
      simp only [List.mem_filter, List.mem_range]
      exact ⟨fun h => hi x h.2, fun ⟨bs, hb, e⟩ => by
        have := closed_foldl hc bs 0 hb h0; rw [e] at this; exact ⟨lt_of_getD this, this⟩⟩, rfl⟩

#guard [press 0 (.app 3), press 3 (.app 3), press 123 (.mul 11), press 118 (.div 7), press 101 (.repl 1 8),
  press 0 (.repl 0 8), press 123 .oct, press 173 .oct, press 26 .bksp, press 2 .bksp] == [3, 33, 1353, 16, 808, 8, 173, 255, 2, 0]
#guard (solve (parse "[9] [*9] [/2] [1->9] [oct] [bksp]") 3).val == 4268
#guard ((solve2 (parse "[9] [*9] [/2] [1->9] [oct] [bksp]")).map (·.val)) == some 35332647

def main : IO Unit := do
  let bs := parse (← IO.FS.readFile "day5/5.txt")
  IO.println s!"{(solve bs 3).val} {((solve2 bs).map (·.val)).elim "no answer" toString}"
