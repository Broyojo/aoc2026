/-! Day 1: product of the 3 most (part 1) / least (part 2) common ids.
Spec: `parse`, `Good`, `Ans`, and the type of `solve` (the answer with a proof, or a proof there is none). -/

/-- Count `m` is strictly more extreme than count `n` (higher if `most`, lower otherwise). -/
abbrev Beats (most : Bool) (m n : Nat) : Prop := if most then n < m else m < n

/-- `a b c` are three different ids from `l`, and each beats every other id in `l`. -/
abbrev Good (most : Bool) (l : List Nat) (a b c : Nat) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ ∀ x ∈ l, x = a ∨ x = b ∨ x = c ∨
    (Beats most (l.count a) (l.count x) ∧ Beats most (l.count b) (l.count x) ∧ Beats most (l.count c) (l.count x))

abbrev Ans (most : Bool) (l : List Nat) (n : Nat) : Prop := ∃ a b c, Good most l a b c ∧ n = a * b * c

/-- There is at most one answer. -/
theorem Ans.unique {most l n m} (h : Ans most l n) (h' : Ans most l m) : n = m := by
  obtain ⟨a, b, c, ⟨_, _, _, ha, hb, hc, g⟩, rfl⟩ := h
  obtain ⟨a', b', c', ⟨_, _, _, ha', hb', hc', g'⟩, rfl⟩ := h'
  have := g a' ha'; have := g b' hb'; have := g c' hc'; have := g' a ha; have := g' b hb; have := g' c hc
  cases most <;> simp only [Beats, Bool.false_eq_true, ite_false, ite_true] at * <;> grind (splits := 100)

/-- Sort so the answer comes first, then search triples in that order. -/
def solve (most : Bool) (l : List Nat) : PSum {n // Ans most l n} (∀ n, ¬ Ans most l n) :=
  let s := l.mergeSort fun x y => Beats most (l.count x) (l.count y)
  match h : s.findSome? fun a => s.findSome? fun b => s.findSome? fun c =>
      if g : Good most l a b c then some (⟨_, a, b, c, g, rfl⟩ : {n // Ans most l n}) else none with
  | some r => .inl r
  | none => .inr fun _ ⟨a, b, c, g@⟨_, _, _, ha, hb, hc, _⟩, _⟩ => by
      simp only [s, List.findSome?_eq_none_iff, List.mem_mergeSort, dite_eq_right_iff,
        reduceCtorEq, imp_false] at h
      exact h a ha b hb c hc g

def answer (most : Bool) (l : List Nat) : Option Nat := match solve most l with | .inl r => some r.val | .inr _ => none

#guard answer true [57,57,55,57,76,78,57,45,43,78,43,76,43,78,57,45,57,76,43,43,76] == some 186276
#guard answer false [57,57,55,57,76,78,57,45,43,78,43,76,43,78,57,45,57,76,43,43,76] == some 193050

/-- The ids: one number per line. -/
def parse (s : String) : List Nat := (s.splitOn "\n").filterMap String.toNat?

def main : IO Unit := do
  let l := parse (← IO.FS.readFile "day1/1.txt")
  IO.println s!"{(answer true l).elim "no answer" toString} {(answer false l).elim "no answer" toString}"
