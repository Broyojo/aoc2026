/-- Waypoint `p` has color `p % 6` (0 = r, 1 = o, 2 = y, 3 = g, 4 = b, 5 = v).
`Next p c d` says: from waypoint `p`, the very next waypoint of color `c` is `d` steps ahead. -/
def Next (p c d : Nat) : Prop :=
  0 < d ∧ (p + d) % 6 = c ∧ ∀ e, 0 < e → e < d → (p + e) % 6 ≠ c

/-- `Walk p prog n`: starting at waypoint `p`, the program travels a total distance of `n`. -/
inductive Walk : Nat → List Nat → Nat → Prop
  | nil (p : Nat) : Walk p [] 0
  | cons {p c d n : Nat} {cs : List Nat} : Next p c d → Walk (p + d) cs n → Walk p (c :: cs) (d + n)

/-- The formula: distance to the next waypoint of color `c`. -/
def step (p c : Nat) : Nat := (c + 5 - p % 6) % 6 + 1

/-- Total distance of a program started at waypoint `p`. -/
def dist (p : Nat) : List Nat → Nat
  | [] => 0
  | c :: cs => step p c + dist (p + step p c) cs

theorem step_next (p c : Nat) (hc : c < 6) : Next p c (step p c) := by
  unfold Next step
  refine ⟨by omega, by omega, ?_⟩
  intro e h1 h2
  omega

theorem next_unique {p c d d' : Nat} (h : Next p c d) (h' : Next p c d') : d = d' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have := h3 d' h1'
  have := h3' d h1
  omega

/-- The formula produces a valid walk. -/
theorem dist_walk (prog : List Nat) (h : ∀ c ∈ prog, c < 6) : ∀ p, Walk p prog (dist p prog) := by
  induction prog with
  | nil => exact fun p => Walk.nil p
  | cons c cs ih =>
    intro p
    exact Walk.cons (step_next p c (h c (by simp))) (ih (fun x hx => h x (by simp [hx])) _)

/-- Any valid walk has exactly the distance the formula gives. -/
theorem walk_dist {p n : Nat} {prog : List Nat} (h : ∀ c ∈ prog, c < 6) (w : Walk p prog n) :
    n = dist p prog := by
  induction w with
  | nil p => rfl
  | @cons p c d n cs hn _ ih =>
    have hd : d = step p c := next_unique hn (step_next p c (h c (by simp)))
    subst hd
    simp [dist, ih (fun x hx => h x (by simp [hx]))]

def parse (s : String) : List Nat := s.toList.filterMap fun ch => "roygbv".toList.idxOf? ch

example : dist 0 (parse "obbvb") = 16 := by decide
example : dist 0 (parse "roygbv") = 11 := by decide
example : dist 0 (parse "vbgyor") = 30 := by decide
example : dist 0 (parse "vvvvvv") = 35 := by decide

def main (args : List String) : IO Unit := do
  IO.println (dist 0 (parse (← IO.FS.readFile (args.getD 0 "2.txt"))))
