/-- `a b c` are three different ids that no other id in `l` beats. -/
abbrev Top3 (l : List Nat) (a b c : Nat) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x ∈ l, x = a ∨ x = b ∨ x = c ∨
    (l.count x ≤ l.count a ∧ l.count x ≤ l.count b ∧ l.count x ≤ l.count c)

/-- Guess by sorting, then check. The return type is the proof. -/
def solve (l : List Nat) : Option {n // ∃ a b c, Top3 l a b c ∧ n = a * b * c} :=
  match l.eraseDups.mergeSort (fun x y => l.count x ≥ l.count y) with
  | a :: b :: c :: _ => if h : Top3 l a b c then some ⟨a * b * c, a, b, c, h, rfl⟩ else none
  | _ => none
