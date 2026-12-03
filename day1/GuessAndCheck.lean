/-- `a b c` are three different ids from `l` that no other id in `l` beats. -/
abbrev Good (l : List Nat) (a b c : Nat) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ ∀ x ∈ l, x = a ∨ x = b ∨ x = c ∨
    (l.count x ≤ l.count a ∧ l.count x ≤ l.count b ∧ l.count x ≤ l.count c)

/-- Sort the ids by how common they are, take the first three, and double-check them. -/
def solve (l : List Nat) : Option Nat :=
  match l.eraseDups.mergeSort (fun x y => l.count x ≥ l.count y) with
  | a :: b :: c :: _ => if Good l a b c then some (a * b * c) else none
  | _ => none

/-- Whatever `solve` returns is the product of a good triple. -/
theorem solve_correct (l : List Nat) (n : Nat) (h : solve l = some n) :
    ∃ a b c, Good l a b c ∧ n = a * b * c := by
  unfold solve at h
  split at h
  · next a b c _ _ =>
    split at h
    · next g => exact ⟨a, b, c, g, (Option.some.inj h).symm⟩
    · cases h
  · cases h
