/-! Day 4: shortest instruction list whose repetition reprints a barcode (`?` = any colour).
Part 1: sum over the lines. Part 2: the lines joined into one barcode.
Spec: `Prints`, `IsMin`, and the type of `minLen`. -/

/-- Repeating the instructions `w` gives the barcode `s`: every known colour of `s` matches. -/
abbrev Prints (w s : Array Char) : Prop :=
  0 < w.size ∧ ∀ i < s.size, s.getD i '?' = '?' ∨ s.getD i '?' = w.getD (i % w.size) '?'

/-- `k` is the fewest instructions that reprint `s`. -/
def IsMin (s : Array Char) (k : Nat) : Prop :=
  (∃ w, w.size = k ∧ Prints w s) ∧ ∀ w, Prints w s → k ≤ w.size

theorem IsMin.unique {s k k'} (h : IsMin s k) (h' : IsMin s k') : k = k' := by
  obtain ⟨⟨w, rfl, hw⟩, m⟩ := h; obtain ⟨⟨w', rfl, hw'⟩, m'⟩ := h'; exact Nat.le_antisymm (m w' hw') (m' w hw)

/-- Positions that agree mod `p` never hold two different known colours. -/
def Consistent (s : Array Char) (p : Nat) : Prop :=
  ∀ i < s.size, ∀ j < s.size, i % p = j % p →
    s.getD i '?' = '?' ∨ s.getD j '?' = '?' ∨ s.getD i '?' = s.getD j '?'

theorem consistent_of_prints {w s} (h : Prints w s) : Consistent s w.size := fun i hi j hj e => by
  rcases h.2 i hi with h1 | h1 <;> rcases h.2 j hj with h2 | h2 <;> simp_all

/-- Instruction `r`: the first known colour at positions `r, r + p, r + 2p, …`. -/
def cand (s : Array Char) (p : Nat) : Array Char := Array.ofFn fun (r : Fin p) =>
  (((List.range' r (s.size / p + 1) p).map (s.getD · '?')).find? (· ≠ '?')).getD '?'

theorem prints_cand {s p} (hp : 0 < p) (hc : Consistent s p) : Prints (cand s p) s := by
  refine ⟨by simp [cand]; omega, fun i hi => ?_⟩
  by_cases hq : s.getD i '?' = '?'
  · exact .inl hq
  refine .inr ?_
  have hm : s.getD i '?' ∈ (List.range' (i % p) (s.size / p + 1) p).map (s.getD · '?') :=
    List.mem_map.2 ⟨i, List.mem_range'.2 ⟨i / p, by
      have := Nat.div_le_div_right (c := p) (Nat.le_of_lt hi); omega, (Nat.mod_add_div i p).symm⟩, rfl⟩
  simp only [cand, Array.size_ofFn, Array.getD, Nat.mod_lt _ hp, dite_true, Array.getInternal_eq_getElem,
    Array.getElem_ofFn]
  generalize hF : List.find? _ _ = F
  cases F with
  | none => exact absurd (List.find?_eq_none.1 hF _ hm) (by simpa using hq)
  | some y =>
    have hy := List.find?_some hF
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some hF)
    obtain ⟨m, -, rfl⟩ := List.mem_range'.1 hj
    simp only [decide_eq_true_eq] at hy
    have := hc i hi (i % p + p * m)
    by_cases hjs : i % p + p * m < s.size <;> simp_all [Nat.add_mul_mod_self_left]

/-- Check `Prints` with `w` computed once (not once per position). -/
def works (w s : Array Char) : Bool := decide (Prints w s)

/-- The fewest instructions for `s`, with the proof: the first `p` whose candidate works. -/
def minLen (s : Array Char) : {k // IsMin s k} :=
  match h : (List.range' 1 (s.size + 1)).find? (fun p => works (cand s p) s) with
  | some k => ⟨k, by
      obtain ⟨hk, hr, hlt⟩ := List.find?_range'_eq_some.1 h
      simp only [works, decide_eq_true_eq, List.mem_range'_1, Bool.not_eq_true', decide_eq_false_iff_not] at hk hr hlt
      exact ⟨⟨cand s k, by simp [cand], hk⟩, fun w hw => Nat.le_of_not_lt fun hl =>
        hlt _ hw.1 hl (prints_cand hw.1 (consistent_of_prints hw))⟩⟩
  | none => absurd (prints_cand (s := s) (p := s.size + 1) (Nat.succ_pos _) fun i hi j hj e => by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at e; simp [e])
      (by simpa [works] using List.find?_eq_none.1 h (s.size + 1) (by simp))

def part1 (input : String) : Nat :=
  (((input.splitOn "\n").filter (· ≠ "")).map fun l => (minLen l.toList.toArray).val).sum

def part2 (input : String) : Nat := (minLen (input.toList.filter (· ≠ '\n')).toArray).val

#guard part1 "rgbrgbrgbr\n?rv\no??v???y\n??bg?v??\n??b?????\n???" == 16
#guard part2 "rro??\n?g\n?g???\n??r?????\n??g?\n??\nyy?v?o\n???v\nb?g??\n?y??v?or\n????r?o\n??\n?????\n?r??v?r" == 16

def main : IO Unit := do
  let input ← IO.FS.readFile "day4/4.txt"
  IO.println s!"{part1 input} {part2 input}"
