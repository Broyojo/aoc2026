/-- `a b c` are three different ids that no other id in `l` beats. -/
abbrev Good (l : List Nat) (a b c : Nat) : Prop :=
  a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ ∀ x ∈ l, x = a ∨ x = b ∨ x = c ∨
    (l.count x ≤ l.count a ∧ l.count x ≤ l.count b ∧ l.count x ≤ l.count c)

/-- `n` is the product of three such ids, all taken from `l`. -/
abbrev Ans (l : List Nat) (n : Nat) : Prop :=
  ∃ a ∈ l, ∃ b ∈ l, ∃ c ∈ l, Good l a b c ∧ n = a * b * c

/-- Try every triple. Obviously right, hopelessly slow. -/
def slow (l : List Nat) : PSum {n // Ans l n} (∀ n, ¬ Ans l n) :=
  match h : l.attach.findSome? fun a : {x // x ∈ l} => l.attach.findSome? fun b : {x // x ∈ l} =>
      l.attach.findSome? fun c : {x // x ∈ l} =>
        if g : Good l a b c then some (⟨_, a, a.2, b, b.2, c, c.2, g, rfl⟩ : {n // Ans l n}) else none with
  | some r => .inl r
  | none => .inr fun n ⟨a, ha, b, hb, c, hc, g, _⟩ => by
      have := List.findSome?_eq_none_iff.mp (List.findSome?_eq_none_iff.mp
        (List.findSome?_eq_none_iff.mp h ⟨a, ha⟩ (List.mem_attach ..)) ⟨b, hb⟩ (List.mem_attach ..))
        ⟨c, hc⟩ (List.mem_attach ..)
      rw [dite_eq_left g] at this; cases this

/-- Guess by sorting and check the guess; fall back to `slow` if the check fails. -/
def solve (l : List Nat) : PSum {n // Ans l n} (∀ n, ¬ Ans l n) :=
  match l.eraseDups.mergeSort (fun x y => l.count x ≥ l.count y) with
  | a :: b :: c :: _ =>
    if h : a ∈ l ∧ b ∈ l ∧ c ∈ l ∧ Good l a b c
    then .inl ⟨_, a, h.1, b, h.2.1, c, h.2.2.1, h.2.2.2, rfl⟩ else slow l
  | _ => slow l
