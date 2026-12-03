/-! Day 1: product of the 3 most (part 1) / least (part 2) common ids.
Spec: `Good`, `Ans`, and the type of `solve` (the answer with a proof, or a proof there is none). -/

/-- Count `m` is at least as extreme as count `n` (higher if `most`, lower otherwise). -/
abbrev Beats (most : Bool) (m n : Nat) : Prop := if most then n ≤ m else m ≤ n

/-- `a b c` are three different ids from `l`, and no other id in `l` beats any of them. -/
abbrev Good (most : Bool) (l : List Nat) (a b c : Nat) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ ∀ x ∈ l, x = a ∨ x = b ∨ x = c ∨
    (Beats most (l.count a) (l.count x) ∧ Beats most (l.count b) (l.count x) ∧ Beats most (l.count c) (l.count x))

abbrev Ans (most : Bool) (l : List Nat) (n : Nat) : Prop := ∃ a b c, Good most l a b c ∧ n = a * b * c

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

def main : IO Unit := do
  let l := (← IO.FS.lines "day1/1.txt").toList.filterMap (·.toNat?)
  for most in [true, false] do
    match solve most l with
    | .inl r => IO.println r.val
    | .inr _ => IO.println "no answer"
