/-! General facts about lists that core Lean doesn't state in this form. -/

namespace Aoc

/-- A `flatMap` has no repeats if the outer list has none, each piece has none, and every
element of piece `a` remembers `a` (through `key`), so pieces can't overlap. -/
theorem nodup_flatMap_of_key {α β} {l : List α} {f : α → List β} (key : β → α) (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup) (hk : ∀ a, ∀ b ∈ f a, key b = a) : (l.flatMap f).Nodup :=
  List.pairwise_flatMap.2 ⟨hf, hl.imp fun hne x hx y hy hxy => hne (by rw [← hk _ x hx, hxy, hk _ y hy])⟩

/-- A `filterMap` has no repeats if the list has none and different inputs never give the same output. -/
theorem nodup_filterMap_of_inj {α β} {l : List α} {f : α → Option β} (hl : l.Nodup)
    (hi : ∀ a a' b, f a = some b → f a' = some b → a = a') : (l.filterMap f).Nodup :=
  List.pairwise_filterMap.2 (hl.imp fun hne _ hb _ hb' e => hne (hi _ _ _ hb (e ▸ hb')))


/-! # Counting

"How many X are there?": a list `L` names every X once, so the answer is its length.
`R` says when two descriptions are the same X (for example two orderings of one set of points). -/

/-- `n` is the number of `x` with `P x`, where `x` and `y` with `R x y` count as the same thing
(for example two orderings of the same set of points): some list `L` names every such `x`
(up to `R`), never names the same thing twice, and has length `n`. -/
def CountUpTo {α} (R : α → α → Prop) (P : α → Prop) (n : Nat) : Prop :=
  ∃ L : List α, (∀ x, P x ↔ ∃ y ∈ L, R x y) ∧ L.Pairwise (fun a b => ¬ R a b) ∧ L.length = n

/-- A list of `(a, x)` pairs where every `x` is `f a` and different `a` never give the same
thing up to `R`: counting the `a`s counts the things. Handy when each thing has one
canonical description. -/
theorem CountUpTo.of_canon {α β} {R : α → α → Prop} {P : α → Prop}
    (D : List β) (f : β → α) (hD : D.Nodup)
    (sound : ∀ d ∈ D, P (f d))
    (complete : ∀ x, P x → ∃ d ∈ D, R x (f d))
    (inj : ∀ d ∈ D, ∀ d' ∈ D, R (f d) (f d') → d = d')
    (closed : ∀ x y, R x y → P y → P x) :
    CountUpTo R P D.length := by
  refine ⟨D.map f, fun x => ⟨fun hx => ?_, fun ⟨y, hy, hxy⟩ => ?_⟩, ?_, List.length_map _⟩
  · obtain ⟨d, hd, h⟩ := complete x hx
    exact ⟨f d, List.mem_map_of_mem hd, h⟩
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hy
    exact closed _ _ hxy (sound d hd)
  · exact List.pairwise_map.2 (hD.imp_of_mem fun hd hd' hne h => hne (inj _ hd _ hd' h))


/-! # Character grids (maps in the puzzle input) -/

/-- A map from the puzzle input: rows of characters. Rows may differ in length. -/
structure Grid where
  rows : Array (Array Char)

namespace Grid

/-- One row per non-empty line. -/
def parse (s : String) : Grid :=
  ⟨((s.splitOn "\n").filter (· ≠ "")).toArray.map (·.toList.toArray)⟩

/-- Number of rows. -/
def height (g : Grid) : Nat := g.rows.size

/-- Length of row `r` (0 past the last row). -/
def width (g : Grid) (r : Nat) : Nat := (g.rows[r]?.map (·.size)).getD 0

/-- The character at row `r`, column `c`, or `none` off the map. -/
def get? (g : Grid) (r c : Nat) : Option Char := g.rows[r]?.bind (·[c]?)

/-- The same with integer coordinates; negative ones are off the map. -/
def getI? (g : Grid) (p : Int × Int) : Option Char :=
  if 0 ≤ p.1 ∧ 0 ≤ p.2 then g.get? p.1.toNat p.2.toNat else none

/-- Anything on the map is inside its rows and row widths. -/
theorem get?_bounds {g : Grid} {r c : Nat} {ch : Char} (h : g.get? r c = some ch) :
    r < g.height ∧ c < g.width r := by
  unfold get? at h
  unfold height width
  by_cases hr : r < g.rows.size
  · simp only [hr, getElem?_pos, Option.bind_some, Option.map_some, Option.getD_some, true_and] at h ⊢
    exact Nat.lt_of_not_le fun hc => by simp [hc] at h
  · simp [hr] at h

/-- Every position whose character satisfies `f`, row by row, as `(row, column)`. -/
def cells (g : Grid) (f : Char → Bool) : List (Int × Int) :=
  (List.range g.height).flatMap fun r => (List.range (g.width r)).filterMap fun (c : Nat) =>
    if (g.get? r c).any f then some ((r : Int), (c : Int)) else none

theorem mem_cells (g : Grid) (f : Char → Bool) (p : Int × Int) :
    p ∈ g.cells f ↔ (g.getI? p).any f = true := by
  obtain ⟨r, c⟩ := p
  simp only [cells, getI?, List.mem_flatMap, List.mem_range, List.mem_filterMap,
    Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨r, -, c, -, h, rfl, rfl⟩
    simpa using h
  · intro h
    have hnn : 0 ≤ r ∧ 0 ≤ c := Classical.byContradiction fun hn => by simp [hn] at h
    simp only [hnn, and_self, ite_true] at h
    cases hg : g.get? r.toNat c.toNat with
    | none => simp [hg] at h
    | some ch =>
    obtain ⟨hr, hc⟩ := get?_bounds hg
    exact ⟨r.toNat, hr, c.toNat, hc, h, by omega, by omega⟩

theorem nodup_cells (g : Grid) (f : Char → Bool) : (g.cells f).Nodup := by
  refine nodup_flatMap_of_key (fun p => p.1.toNat) List.nodup_range
    (fun r _ => nodup_filterMap_of_inj List.nodup_range ?_) ?_
  · intro c c' d h h'
    split at h <;> split at h' <;> simp only [Option.some.injEq, reduceCtorEq] at h h'
    subst h; simp only [Prod.mk.injEq] at h'; omega
  · intro r d hd
    simp only [List.mem_filterMap] at hd
    obtain ⟨c, -, h⟩ := hd
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h; simp

end Grid

end Aoc
