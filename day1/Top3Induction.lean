/-
  Product of the three most common ids: a general, number-free correctness proof.

  NOT YET COMPILED. Written without access to a Lean toolchain, so expect to
  fix a lemma name or a `simp` call or two. Plain Lean 4, no Mathlib.
-/

/-- The candidate with the highest count in `l` (0 if there are no candidates). -/
def best (l : List Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    if xs = [] ∨ l.count (best l xs) < l.count x then x else best l xs

/-- Pick the most common id, then the most common of the rest, then again. -/
def solve (l : List Nat) : Nat :=
  let a := best l l
  let b := best l (l.filter (fun x => x != a))
  let c := best l (l.filter (fun x => x != a && x != b))
  a * b * c

/-- What it means for `n` to be the answer for `l`. -/
def IsAnswer (l : List Nat) (n : Nat) : Prop :=
  ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ n = a * b * c ∧
    ∀ x, x ≠ a → x ≠ b → x ≠ c →
      l.count x ≤ l.count a ∧ l.count x ≤ l.count b ∧ l.count x ≤ l.count c

/-- Induction 1: `best` returns one of the candidates. -/
theorem best_mem (l : List Nat) :
    ∀ cands : List Nat, cands ≠ [] → best l cands ∈ cands := by
  intro cands
  induction cands with
  | nil => intro h; exact absurd rfl h
  | cons x xs ih =>
    intro _
    simp only [best]
    split
    · simp
    · next h =>
      have hne : xs ≠ [] := fun e => h (Or.inl e)
      exact List.mem_cons_of_mem _ (ih hne)

/-- Induction 2: no candidate is more common than `best`. -/
theorem best_max (l : List Nat) :
    ∀ cands : List Nat, ∀ y ∈ cands, l.count y ≤ l.count (best l cands) := by
  intro cands
  induction cands with
  | nil => intro y hy; simp at hy
  | cons x xs ih =>
    intro y hy
    rw [List.mem_cons] at hy
    simp only [best]
    split
    · next h =>
      rcases hy with hy | hy
      · rw [hy]; exact Nat.le_refl _
      · rcases h with h | h
        · rw [h] at hy; simp at hy
        · have := ih y hy
          omega
    · next h =>
      rcases hy with hy | hy
      · rw [hy]
        have : ¬ l.count (best l xs) < l.count x := fun e => h (Or.inr e)
        omega
      · exact ih y hy

/-- The main theorem: `solve` is correct on every list with three distinct ids. -/
theorem solve_correct (l : List Nat)
    (h : ∃ p ∈ l, ∃ q ∈ l, ∃ r ∈ l, p ≠ q ∧ p ≠ r ∧ q ≠ r) :
    IsAnswer l (solve l) := by
  obtain ⟨p, hp, q, hq, r, hr, hpq, hpr, hqr⟩ := h
  let a := best l l
  let L2 := l.filter (fun x => x != a)
  let b := best l L2
  let L3 := l.filter (fun x => x != a && x != b)
  let c := best l L3
  -- the second pick exists and differs from the first
  have h2 : L2 ≠ [] := by
    have : p ≠ a ∨ q ≠ a := by omega
    rcases this with h | h
    · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hp, by simpa using h⟩)
    · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hq, by simpa using h⟩)
  have hb : b ∈ L2 := best_mem l L2 h2
  have hba : b ≠ a := by
    have := (List.mem_filter.mp hb).2
    simpa using this
  -- the third pick exists and differs from the first two
  have h3 : L3 ≠ [] := by
    have : (p ≠ a ∧ p ≠ b) ∨ (q ≠ a ∧ q ≠ b) ∨ (r ≠ a ∧ r ≠ b) := by omega
    rcases this with h | h | h
    · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hp, by simpa using h⟩)
    · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hq, by simpa using h⟩)
    · exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hr, by simpa using h⟩)
  have hc : c ∈ L3 := best_mem l L3 h3
  have hcab : c ≠ a ∧ c ≠ b := by
    have := (List.mem_filter.mp hc).2
    simpa using this
  refine ⟨a, b, c, fun e => hba e.symm, fun e => hcab.1 e.symm,
    fun e => hcab.2 e.symm, rfl, ?_⟩
  intro x hxa hxb _
  by_cases hx : x ∈ l
  · exact ⟨best_max l l x hx,
      best_max l L2 x (List.mem_filter.mpr ⟨hx, by simpa using hxa⟩),
      best_max l L3 x (List.mem_filter.mpr ⟨hx, by simpa using ⟨hxa, hxb⟩⟩)⟩
  · simp [List.count_eq_zero_of_not_mem hx]

/-
  Using it on the puzzle input (paste the file in as `ids`):

    def ids : List Nat := [198, 944, 269, ...]
    #eval solve ids

  The proof above never mentions the file, its counts, or the result.
-/
