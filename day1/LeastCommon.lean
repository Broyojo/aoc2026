abbrev Good (l : List Nat) (a b c : Nat) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ ∀ x ∈ l, x = a ∨ x = b ∨ x = c ∨
    (l.count a ≤ l.count x ∧ l.count b ≤ l.count x ∧ l.count c ≤ l.count x)

abbrev Ans (l : List Nat) (n : Nat) : Prop := ∃ a b c, Good l a b c ∧ n = a * b * c

def solve (l : List Nat) : PSum {n // Ans l n} (∀ n, ¬ Ans l n) :=
  let s := l.mergeSort (fun x y => l.count x ≤ l.count y)
  match h : s.findSome? fun a => s.findSome? fun b => s.findSome? fun c =>
      if g : Good l a b c then some (⟨_, a, b, c, g, rfl⟩ : {n // Ans l n}) else none with
  | some r => .inl r
  | none => .inr fun _ ⟨a, b, c, g@⟨_, _, _, ha, hb, hc, _⟩, _⟩ => by
      simp only [s, List.findSome?_eq_none_iff, List.mem_mergeSort, dite_eq_right_iff,
        reduceCtorEq, imp_false] at h
      exact h a ha b hb c hc g

def main : IO Unit := do
  let ids := (← IO.FS.lines "1.txt").toList.filterMap (·.toNat?)
  match solve ids with
  | .inl r => IO.println r.val
  | .inr _ => IO.println "no answer"
