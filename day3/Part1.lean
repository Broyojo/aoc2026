/-
  Day 3, part 1: count the grid-aligned squares whose four corners are all trees.

  What you have to trust (the spec): `Map`, `ofLines`, `IsSquare`, `IsCount`.
  Everything else is checked by Lean: `count_correct` says the fast algorithm's
  answer is the number of squares, and `IsCount.unique` says that number is unique.
-/

/-- `t r c` is true when row `r`, column `c` holds a tree. Off the map there are no trees. -/
abbrev Map := Nat → Nat → Bool

/-- Read the puzzle text: `#` is a tree, anything else (or off the map) is not. -/
def ofLines (g : Array (Array Char)) : Map :=
  fun r c => (g[r]?.bind (·[c]?)) == some '#'

/-- `(r, c, s)` is a square: top-left corner `(r, c)`, side `s > 0`, trees on all four corners. -/
def IsSquare (t : Map) : Nat × Nat × Nat → Prop
  | (r, c, s) => 0 < s ∧ t r c ∧ t r (c + s) ∧ t (r + s) c ∧ t (r + s) (c + s)

/-- `n` is the number of squares: some list holds every square, each exactly once, and has length `n`. -/
def IsCount (t : Map) (n : Nat) : Prop :=
  ∃ L : List (Nat × Nat × Nat), L.Nodup ∧ (∀ q, q ∈ L ↔ IsSquare t q) ∧ L.length = n

/-- The count is well defined: two lists of all the squares, without repeats, are the same length. -/
theorem IsCount.unique {t : Map} {n m : Nat} (h₁ : IsCount t n) (h₂ : IsCount t m) : n = m := by
  obtain ⟨L₁, d₁, m₁, rfl⟩ := h₁
  obtain ⟨L₂, d₂, m₂, rfl⟩ := h₂
  exact ((List.perm_ext_iff_of_nodup d₁ d₂).2 fun q => (m₁ q).trans (m₂ q).symm).length_eq

/-! ## The algorithm

For each row, list its trees. For each pair of trees `c₁ < c₂` in that row, the side is
`s = c₂ - c₁`; check the two trees `s` rows below. About (trees per row)² work per row,
instead of trying every corner and every size. -/

/-- The columns of row `r` (of width `w`) that hold a tree. -/
def rowTrees (t : Map) (w : Nat) (r : Nat) : List Nat := (List.range w).filter (t r ·)

/-- Every square, by its top-left corner and side. `h` rows; row `r` is `w r` wide. -/
def squares (t : Map) (h : Nat) (w : Nat → Nat) : List (Nat × Nat × Nat) :=
  (List.range h).flatMap fun r =>
    let cs := rowTrees t (w r) r
    cs.flatMap fun c₁ => cs.filterMap fun c₂ =>
      if c₁ < c₂ && t (r + (c₂ - c₁)) c₁ && t (r + (c₂ - c₁)) c₂ then some (r, c₁, c₂ - c₁) else none

def count (t : Map) (h : Nat) (w : Nat → Nat) : Nat := (squares t h w).length

/-! ## The proof -/

theorem mem_squares {t : Map} {h : Nat} {w : Nat → Nat}
    (hb : ∀ r c, t r c = true → r < h ∧ c < w r) (q : Nat × Nat × Nat) :
    q ∈ squares t h w ↔ IsSquare t q := by
  obtain ⟨r, c, s⟩ := q
  simp only [squares, rowTrees, IsSquare, List.mem_flatMap, List.mem_filterMap, List.mem_filter,
    List.mem_range, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨r', -, c₁, ⟨-, h₁⟩, c₂, ⟨-, h₂⟩, ⟨⟨hlt, h₃⟩, h₄⟩, rfl, rfl, rfl⟩
    have e : c₁ + (c₂ - c₁) = c₂ := by omega
    exact ⟨by omega, h₁, by rw [e]; exact h₂, h₃, by rw [e]; exact h₄⟩
  · rintro ⟨hs, h₁, h₂, h₃, h₄⟩
    have e : c + s - c = s := by omega
    exact ⟨r, (hb r c h₁).1, c, ⟨(hb r c h₁).2, h₁⟩, c + s, ⟨(hb r _ h₂).2, h₂⟩,
      ⟨⟨by omega, by rw [e]; exact h₃⟩, by rw [e]; exact h₄⟩, rfl, rfl, e⟩

theorem nodup_squares (t : Map) (h : Nat) (w : Nat → Nat) : (squares t h w).Nodup := by
  -- Every entry made at row `r`, corner `c₁` starts with `(r, c₁, _)`.
  have shape : ∀ {r c₁ : Nat} {cs : List Nat} {q : Nat × Nat × Nat},
      q ∈ cs.filterMap (fun c₂ => if c₁ < c₂ && t (r + (c₂ - c₁)) c₁ && t (r + (c₂ - c₁)) c₂
        then some (r, c₁, c₂ - c₁) else none) →
      q.1 = r ∧ q.2.1 = c₁ ∧ ∃ c₂, c₁ < c₂ ∧ q.2.2 = c₂ - c₁ := by
    intro r c₁ cs q hq
    simp only [List.mem_filterMap, Option.ite_none_right_eq_some, Option.some.injEq,
      Bool.and_eq_true, decide_eq_true_eq] at hq
    obtain ⟨c₂, -, ⟨⟨hlt, -⟩, -⟩, rfl⟩ := hq
    exact ⟨rfl, rfl, c₂, hlt, rfl⟩
  have sorted : ∀ w r, (rowTrees t w r).Pairwise (· < ·) :=
    fun w r => (List.pairwise_lt_range).filter _
  unfold squares
  refine List.pairwise_flatMap.2 ⟨fun r _ => List.pairwise_flatMap.2 ⟨fun c₁ _ => ?_, ?_⟩, ?_⟩
  · -- one row, one corner: different `c₂` give different sides
    refine List.pairwise_filterMap.2 ((sorted _ r).imp fun {a b} hab x hx y hy => ?_)
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, Bool.and_eq_true,
      decide_eq_true_eq] at hx hy
    obtain ⟨⟨⟨h1, -⟩, -⟩, rfl⟩ := hx
    obtain ⟨⟨⟨h2, -⟩, -⟩, rfl⟩ := hy
    simp only [ne_eq, Prod.mk.injEq, not_and]
    omega
  · -- one row: different corners
    refine (sorted _ r).imp fun {a b} hab x hx y hy => ?_
    have := (shape hx).2.1; have := (shape hy).2.1
    intro e; subst e; omega
  · -- different rows
    refine List.pairwise_lt_range.imp fun {a b} hab x hx y hy => ?_
    simp only [List.mem_flatMap] at hx hy
    obtain ⟨_, -, hx⟩ := hx; obtain ⟨_, -, hy⟩ := hy
    have := (shape hx).1; have := (shape hy).1
    intro e; subst e; omega

/-- **Main theorem.** If every tree lies inside the `h` rows and row widths `w`,
`count` is the number of squares. -/
theorem count_correct {t : Map} {h : Nat} {w : Nat → Nat}
    (hb : ∀ r c, t r c = true → r < h ∧ c < w r) : IsCount t (count t h w) :=
  ⟨_, nodup_squares t h w, mem_squares hb, rfl⟩

/-! ## Running it on the puzzle text -/

def width (g : Array (Array Char)) (r : Nat) : Nat := (g[r]?.map (·.size)).getD 0

/-- The real map has no trees outside its rows and row widths. -/
theorem ofLines_bounds (g : Array (Array Char)) :
    ∀ r c, ofLines g r c = true → r < g.size ∧ c < width g r := by
  intro r c ht
  simp only [ofLines, width, beq_iff_eq] at ht ⊢
  by_cases hr : r < g.size
  · simp only [hr, getElem?_pos, Option.bind_some, Option.map_some, Option.getD_some,
      true_and] at ht ⊢
    by_cases hc : c < g[r].size
    · exact hc
    · simp [hc] at ht
  · simp [hr] at ht

/-- The answer for a map, together with the proof that it is the number of squares. -/
def solve (g : Array (Array Char)) : {n // IsCount (ofLines g) n} :=
  ⟨count (ofLines g) g.size (width g), count_correct (ofLines_bounds g)⟩

def parse (s : String) : Array (Array Char) :=
  ((s.splitOn "\n").filter (· ≠ "")).toArray.map (·.toList.toArray)

-- The examples from the puzzle text.
#guard (solve (parse "#...#\n.....\n.....\n.....\n#...#")).val == 1
#guard (solve (parse "#.###\n.##.#\n##.##\n.#.#.\n.##.#")).val == 1
#guard (solve (parse "#...#..\n.......\n..#...#\n.......\n#...#..\n.......\n..#...#")).val == 2
#guard (solve (parse ".##..\n.##.#\n.....\n#.##.\n..##.")).val == 2
#guard (solve (parse "#.#.#\n.....\n#.#.#\n.....\n#.#.#")).val == 5
#guard (solve (parse "#####\n#####\n#####\n#####\n#####")).val == 30

def main : IO Unit := do
  IO.println (solve (parse (← IO.FS.readFile "3.txt"))).val
