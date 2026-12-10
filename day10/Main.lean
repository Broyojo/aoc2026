import Std.Data.HashMap
import Std.Data.HashSet
import Aoc
open Aoc

/-! Day 10: get every robot onto its own shelter in as few instructions as possible. Part 1: each
instruction moves one robot; part 2: each is broadcast to all robots at once.
Spec: `parse`, `start`, `Move`, `push`, `Bcast`, `Done`, `Run`, `MinRun`, `ProdOf`, and the type of `solve`. -/

abbrev Pos := Int × Int
def dirs : List Pos := [(-1, 0), (1, 0), (0, -1), (0, 1)]
def mv (p d : Pos) : Pos := (p.1 + d.1, p.2 + d.2)

/-- A path or shelter (anything on the map but a crystal). -/
def isOpen (g : Grid) (p : Pos) : Bool := (g.getI? p).any (· != '#')

/-- The robots, in reading order. -/
def start (g : Grid) : List Pos := g.cells (· == '@')

/-- One instruction: robot `i` steps up, down, left or right onto an open tile no robot is on. -/
def Move (g : Grid) (s t : List Pos) : Prop :=
  ∃ i, ∃ h : i < s.length, ∃ d ∈ dirs, isOpen g (mv s[i] d) ∧ mv s[i] d ∉ s ∧ t = s.set i (mv s[i] d)

/-- Every robot on a shelter, each on its own. -/
abbrev Done (g : Grid) (s : List Pos) : Prop := s.Nodup ∧ ∀ p ∈ s, g.getI? p = some 'S'

/-- `n` steps of `R` lead from `x` to `z`. -/
inductive Run {α} (R : α → α → Prop) : α → Nat → α → Prop
  | nil x : Run R x 0 x
  | cons {x y n z} : R x y → Run R y n z → Run R x (n + 1) z

/-- Broadcast: every robot steps the same way if it can (the tile is open and no robot is on it). -/
def push (g : Grid) (s : List Pos) (d : Pos) : List Pos :=
  s.map fun p => if isOpen g (mv p d) ∧ mv p d ∉ s then mv p d else p

def Bcast (g : Grid) (s t : List Pos) : Prop := ∃ d ∈ dirs, t = push g s d

/-- `n` instructions (steps of `R`) can get every robot sheltered, and no fewer can. -/
def MinRun (R : List Pos → List Pos → Prop) (g : Grid) (n : Nat) : Prop :=
  (∃ e, Run R (start g) n e ∧ Done g e) ∧ ∀ m e, Run R (start g) m e → Done g e → n ≤ m

/-- `v` is the product of the regions' fewest instructions (`Move` for part 1, `Bcast` for part 2). -/
def ProdOf (R : Grid → List Pos → List Pos → Prop) : List Grid → Nat → Prop
  | [], v => v = 1
  | g :: gs, v => ∃ n w, MinRun (R g) g n ∧ ProdOf R gs w ∧ v = n * w

def parse (s : String) : List Grid := ((s.splitOn "\n\n").filter (·.trimAscii.toString ≠ "")).map Grid.parse

theorem ProdOf.unique {R} : ∀ {gs v w}, ProdOf R gs v → ProdOf R gs w → v = w
  | [], _, _, h, h' => h.trans h'.symm
  | _ :: _, _, _, ⟨n, w, hn, hw, e⟩, ⟨n', w', hn', hw', e'⟩ => by
    rw [e, e', Nat.le_antisymm (hn.2 _ _ hn'.1.choose_spec.1 hn'.1.choose_spec.2) (hn'.2 _ _ hn.1.choose_spec.1 hn.1.choose_spec.2),
      ProdOf.unique hw hw']

/-! A run inside a finite list of states can be shortened to fewer steps than the list has entries. -/

inductive RunIn {α} (R : α → α → Prop) (U : List α) : α → Nat → α → Prop
  | nil {x} : x ∈ U → RunIn R U x 0 x
  | cons {x y n z} : x ∈ U → R x y → RunIn R U y n z → RunIn R U x (n + 1) z

theorem RunIn.mono {α R} {U V : List α} (hs : U ⊆ V) {x n z} (h : RunIn R U x n z) : RunIn R V x n z := by
  induction h with
  | nil hx => exact .nil (hs hx)
  | cons hx hr _ ih => exact .cons (hs hx) hr ih

theorem RunIn.run {α R} {U : List α} {x n z} (h : RunIn R U x n z) : Run R x n z := by
  induction h with
  | nil => exact .nil _
  | cons _ hr _ ih => exact .cons hr ih

/-- Either the run never visits `x`, or it has a tail from `x` that never comes back to `x`. -/
theorem last_visit {α} [DecidableEq α] {R} {U : List α} (x : α) {w n z} (h : RunIn R U w n z) :
    RunIn R (U.erase x) w n z ∨ ∃ k ≤ n, (k = 0 ∧ z = x) ∨ ∃ y, ∃ k', k = k' + 1 ∧ R x y ∧ RunIn R (U.erase x) y k' z := by
  induction h with
  | @nil w hw =>
    by_cases e : w = x
    · exact .inr ⟨0, Nat.le_refl _, .inl ⟨rfl, e⟩⟩
    · exact .inl (.nil ((List.mem_erase_of_ne e).2 hw))
  | @cons w y n z hw hr _ ih =>
    rcases ih with ih | ⟨k, hk, hk'⟩
    · by_cases e : w = x
      · subst e; exact .inr ⟨n + 1, Nat.le_refl _, .inr ⟨y, n, rfl, hr, ih⟩⟩
      · exact .inl (.cons ((List.mem_erase_of_ne e).2 hw) hr ih)
    · exact .inr ⟨k, by omega, hk'⟩

theorem short {α} [DecidableEq α] {R} : ∀ (U : List α) {x n z}, RunIn R U x n z → ∃ m < U.length, RunIn R U x m z
  | U, x, n, z, h => by
    have hx : x ∈ U := by cases h <;> assumption
    have hl : (U.erase x).length + 1 = U.length := by rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega
    rcases last_visit x h with h' | ⟨k, -, ⟨-, rfl⟩ | ⟨y, k', -, hr, h'⟩⟩
    · obtain ⟨m, hm, h''⟩ := short (U.erase x) h'; exact ⟨m, by omega, h''.mono (List.erase_subset)⟩
    · exact ⟨0, by omega, .nil hx⟩
    · obtain ⟨m, hm, h''⟩ := short (U.erase x) h'; exact ⟨m + 1, by omega, .cons hx hr (h''.mono List.erase_subset)⟩
termination_by U => U.length
decreasing_by all_goals (rw [List.length_erase_of_mem hx]; have := List.length_pos_of_mem hx; omega)

/-- All lists of `n` entries from `C`. -/
def tuples {α} (C : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => C.flatMap fun c => (tuples C n).map (c :: ·)

theorem mem_tuples {α} (C : List α) : ∀ n l, l ∈ tuples C n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ C
  | 0, l => by cases l <;> simp [tuples]
  | n + 1, l => by cases l <;> simp [tuples, mem_tuples C n]; grind

theorem sum_const {α} (C : List α) (K : Nat) : (C.map fun _ => K).sum = C.length * K := by
  induction C <;> simp_all [Nat.succ_mul, Nat.add_comm]

theorem length_tuples {α} (C : List α) : ∀ n, (tuples C n).length = C.length ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [tuples, List.length_flatMap, List.length_map, length_tuples C n, Nat.pow_succ, sum_const, Nat.mul_comm]

/-! Lower bound: `dist` never drops by more than one between neighbours and is 0 on shelters, so the
total distance of the robots drops by at most one per instruction. -/

abbrev cells (g : Grid) := g.cells (· != '#')
abbrev Dist := Std.HashMap Pos Nat

def val (g : Grid) (D : Dist) (p : Pos) : Nat := D.getD p (if g.getI? p = some 'S' then 0 else 1000000)

theorem cell_iff {g p} : p ∈ cells g ↔ isOpen g p = true := Grid.mem_cells ..

theorem foldl_min (l : List Nat) : ∀ a, l.foldl min a ≤ a ∧ ∀ y ∈ l, l.foldl min a ≤ y := by
  induction l with
  | nil => simp
  | cons b l ih =>
    intro a; obtain ⟨h1, h2⟩ := ih (min a b); have := Nat.min_le_left a b; have := Nat.min_le_right a b
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]; exact ⟨by omega, by omega, h2⟩

/-- The best value `p` could take from its open neighbours. -/
def better (g : Grid) (D : Dist) (p : Pos) : Nat :=
  ((dirs.filter fun d => isOpen g (mv p d)).map fun d => val g D (mv p d) + 1).foldl min (val g D p)

theorem better_le (g D p) : better g D p ≤ val g D p ∧ ∀ d ∈ dirs, isOpen g (mv p d) → better g D p ≤ val g D (mv p d) + 1 :=
  ⟨(foldl_min _ _).1, fun d hd ho => (foldl_min _ _).2 _ (List.mem_map.2 ⟨d, List.mem_filter.2 ⟨hd, ho⟩, rfl⟩)⟩

theorem val_ins (g D p x q) : val g (D.insert p x) q = if p = q then x else val g D q := by
  simp [val, Std.HashMap.getD_insert]

theorem mv_back {p d} (hd : d ∈ dirs) : ∃ d' ∈ dirs, mv (mv p d) d' = p := by
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨(1, 0), by simp [dirs], by ext <;> simp [mv] <;> omega⟩
  · exact ⟨(-1, 0), by simp [dirs], by ext <;> simp [mv] <;> omega⟩
  · exact ⟨(0, 1), by simp [dirs], by ext <;> simp [mv] <;> omega⟩
  · exact ⟨(0, -1), by simp [dirs], by ext <;> simp [mv] <;> omega⟩

theorem mv_ne {p d} (hd : d ∈ dirs) : mv p d ≠ p := by
  simp only [dirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> simp [mv, Prod.ext_iff] <;> omega

def Lip (g : Grid) (D : Dist) (q : List Pos) : Prop :=
  ∀ p ∈ cells g, p ∉ q → ∀ d ∈ dirs, isOpen g (mv p d) → val g D p ≤ val g D (mv p d) + 1
def ZeroAt (g : Grid) (D : Dist) : Prop := ∀ p, g.getI? p = some 'S' → val g D p = 0

def dsum (g : Grid) (D : Dist) : Nat := ((cells g).map (val g D)).sum

theorem sum_le {α} (l : List α) (f h : α → Nat) (H : ∀ x ∈ l, f x ≤ h x) : (l.map f).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; have := H a (by simp); have := ih fun y hy => H y (by simp [hy]); omega

theorem sum_lt {α} (l : List α) (f h : α → Nat) (H : ∀ x ∈ l, f x ≤ h x) (H' : ∃ x ∈ l, f x < h x) :
    (l.map f).sum < (l.map h).sum := by
  induction l with
  | nil => simp at H'
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    have := H a (by simp); rcases H' with ⟨x, hx, hlt⟩; rcases List.mem_cons.1 hx with rfl | hx
    · have := sum_le l f h fun y hy => H y (by simp [hy]); omega
    · have := ih (fun y hy => H y (by simp [hy])) ⟨x, hx, hlt⟩; omega

/-- Lower `val` from the worklist until no tile can be lowered (a breadth-first search, as relaxation). -/
def relax (g : Grid) (D : Dist) (q : List Pos) (hz : ZeroAt g D) (hl : Lip g D q) : {D : Dist // ZeroAt g D ∧ Lip g D []} :=
  match q with
  | [] => ⟨D, hz, hl⟩
  | p :: q =>
    if h : isOpen g p ∧ better g D p < val g D p then
      relax g (D.insert p (better g D p)) (dirs.map (mv p) ++ q)
        (fun r hr => by rw [val_ins]; split
                        · subst_vars; have := hz _ hr; omega
                        · exact hz r hr)
        (fun r hr hq d hd ho => by
          simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at hq
          have hne : ∀ d' ∈ dirs, p ≠ mv r d' := fun d' hd' e => by
            obtain ⟨d'', hd'', e'⟩ := mv_back (p := r) hd'; exact hq.1 d'' hd'' (by rw [e]; exact e')
          rw [val_ins, val_ins]; simp only [hne d hd, ↓reduceIte]; split
          · subst_vars; exact (better_le g D _).2 d hd ho
          · exact hl r hr (by simp only [List.mem_cons, not_or]; exact ⟨Ne.symm ‹¬p = r›, hq.2⟩) d hd ho)
    else relax g D q hz fun r hr hq d hd ho => by
      by_cases e : r = p
      · subst e; have := (better_le g D r).2 d hd ho; have := cell_iff.1 hr; simp_all; omega
      · exact hl r hr (by simp [e, hq]) d hd ho
termination_by (dsum g D, q.length)
decreasing_by
  · exact Prod.Lex.left _ _ (sum_lt _ _ _ (fun r _ => by
    rw [val_ins]; split
    · subst_vars; exact Nat.le_of_lt h.2
    · exact Nat.le_refl _)
      ⟨p, cell_iff.2 h.1, by simp [val_ins, h.2]⟩)
  · exact Prod.Lex.right _ (by simp)

/-! The total distance of the robots is a lower bound on the instructions still needed. -/

def hsum (g : Grid) (D : Dist) (s : List Pos) : Nat := (s.map (val g D)).sum

theorem sum_set {α} (f : α → Nat) : ∀ (l : List α) i (h : i < l.length) a,
    ((l.set i a).map f).sum + f l[i] = (l.map f).sum + f a
  | [], _, h, _ => by simp at h
  | x :: l, 0, _, a => by simp; omega
  | x :: l, i + 1, h, a => by
    have := sum_set f l i (by simpa using h) a
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]; omega

theorem move_cells {g s t} (h : Move g s t) (hs : ∀ p ∈ s, p ∈ cells g) : ∀ p ∈ t, p ∈ cells g := by
  obtain ⟨i, hi, d, hd, ho, -, rfl⟩ := h
  intro p hp; rcases List.mem_or_eq_of_mem_set hp with hp | rfl
  · exact hs p hp
  · exact cell_iff.2 ho

theorem lower {g D} (hz : ZeroAt g D) (hl : Lip g D []) {s m e} (h : Run (Move g) s m e) (hd : Done g e)
    (hs : ∀ p ∈ s, p ∈ cells g) : hsum g D s ≤ m := by
  induction h with
  | nil => simp only [hsum]; rw [List.map_congr_left fun p hp => hz p (hd.2 p hp), sum_const]; simp
  | @cons s t n e hm _ ih =>
    have := ih hd (move_cells hm hs)
    obtain ⟨i, hi, d, hdir, ho, -, rfl⟩ := hm
    have := sum_set (val g D) s i hi (mv s[i] d); have := hl _ (hs _ (List.getElem_mem hi)) (by simp) d hdir ho
    unfold hsum at *; omega

/-! Depth-first search for runs of at most `b` instructions, cut off by the lower bound. -/

def moves (g : Grid) (s : List Pos) : List (List Pos) :=
  (List.range s.length).flatMap fun i => dirs.filterMap fun d =>
    if h : i < s.length then (if isOpen g (mv s[i] d) ∧ mv s[i] d ∉ s then some (s.set i (mv s[i] d)) else none) else none

theorem mem_moves {g s t} : t ∈ moves g s ↔ Move g s t := by
  simp only [moves, List.mem_flatMap, List.mem_range, List.mem_filterMap, Move]
  constructor
  · rintro ⟨i, hi, d, hd, h⟩; simp only [hi, dite_true] at h; split at h <;> simp at h
    exact ⟨i, hi, d, hd, by simp_all⟩
  · rintro ⟨i, hi, d, hd, ho, hn, rfl⟩; exact ⟨i, hi, d, hd, by simp [hi, ho, hn]⟩

/-- The first `t` in `ts` for which `f` succeeds, or proof that it fails on all. -/
def firstOf {α} {A : α → Type} {B : α → Prop} : (ts : List α) → ((t : α) → t ∈ ts → PSum (A t) (B t)) →
    PSum ((t : α) ×' t ∈ ts ×' A t) (∀ t ∈ ts, B t)
  | [], _ => .inr (by simp)
  | t :: ts, f => match f t (by simp) with
    | .inl a => .inl ⟨t, by simp, a⟩
    | .inr b => match firstOf ts fun u hu => f u (by simp [hu]) with
      | .inl ⟨u, hu, a⟩ => .inl ⟨u, by simp [hu], a⟩
      | .inr h => .inr fun u hu => by
        rcases List.mem_cons.1 hu with rfl | hu
        · exact b
        · exact h u hu

def dfs (g : Grid) (D : Dist) (hz : ZeroAt g D) (hl : Lip g D []) : (b : Nat) → (s : List Pos) → (∀ p ∈ s, p ∈ cells g) →
    PSum {r : Nat × List Pos // r.1 ≤ b ∧ Run (Move g) s r.1 r.2 ∧ Done g r.2} (∀ m e, m ≤ b → Run (Move g) s m e → ¬ Done g e)
  | b, s, hs =>
    if hd : Done g s then .inl ⟨(0, s), Nat.zero_le _, .nil _, hd⟩ else
    match b with
    | 0 => .inr fun m e hm hr hde => by
      cases hr with
      | nil => exact hd hde
      | cons => omega
    | b + 1 =>
      if hh : b + 1 < hsum g D s then .inr fun m e hm hr hde => by have := lower hz hl hr hde hs; omega
      else match firstOf (moves g s) fun t ht => dfs g D hz hl b t (move_cells (mem_moves.1 ht) hs) with
      | .inl ⟨t, ht, ⟨(m, e), hm, hr, hde⟩⟩ => .inl ⟨(m + 1, e), by simpa using hm, .cons (mem_moves.1 ht) hr, hde⟩
      | .inr h => .inr fun m e hm hr hde => by
          cases hr with
          | nil => exact hd hde
          | cons hmv hr => exact h _ (mem_moves.2 hmv) _ e (by omega) hr hde

theorem start_cells (g : Grid) : ∀ p ∈ start g, p ∈ cells g := fun p hp => by
  rw [start, Grid.mem_cells] at hp; rw [Grid.mem_cells]; cases e : g.getI? p <;> simp_all

/-- A run that gets everyone sheltered can be cut to fewer steps than there are possible positions. -/
theorem no_run {R : List Pos → List Pos → Prop} {g : Grid} (hR : ∀ s t, R s t → (∀ p ∈ s, p ∈ cells g) → t.length = s.length ∧ ∀ p ∈ t, p ∈ cells g)
    {b} (h : ∀ m e, m ≤ b → Run R (start g) m e → ¬ Done g e) (hc : ¬ b < (cells g).length ^ (start g).length) :
    ∀ m e, Run R (start g) m e → ¬ Done g e := fun _ e hr hde => by
  let U := tuples (cells g) (start g).length
  have inU : ∀ {s m e}, s ∈ U → Run R s m e → RunIn R U s m e := fun hs hr => by
    induction hr with
    | nil => exact .nil hs
    | @cons s t n e hm _ ih =>
      refine .cons hs hm (ih ?_)
      rw [mem_tuples] at hs ⊢; have := hR s t hm hs.2; exact ⟨this.1.trans hs.1, this.2⟩
  obtain ⟨m, hm, hr'⟩ := short U (inU ((mem_tuples _ _ _).2 ⟨rfl, start_cells g⟩) hr)
  rw [length_tuples] at hm; exact h m e (by omega) hr'.run hde

/-- Try `b = lower bound, lower bound + 1, …` with a search `inner` that finds a run of at most `b`
steps or shows there is none. -/
def outer {R : List Pos → List Pos → Prop} (g : Grid) (hR : ∀ s t, R s t → (∀ p ∈ s, p ∈ cells g) → t.length = s.length ∧ ∀ p ∈ t, p ∈ cells g)
    (inner : (b : Nat) → PSum {r : Nat × List Pos // r.1 ≤ b ∧ Run R (start g) r.1 r.2 ∧ Done g r.2}
      (∀ m e, m ≤ b → Run R (start g) m e → ¬ Done g e))
    (b : Nat) (hb : ∀ m e, Run R (start g) m e → Done g e → b ≤ m) : PSum {n // MinRun R g n} (∀ n, ¬ MinRun R g n) :=
  match inner b with
  | .inl ⟨(m, e), hm, hr, hde⟩ => .inl ⟨b, ⟨e, by have := hb _ _ hr hde; rwa [show b = m by omega], hde⟩, hb⟩
  | .inr h =>
    if hc : b < (cells g).length ^ (start g).length then outer g hR inner (b + 1) fun m e hr hde => by
      have := hb m e hr hde; exact Classical.byContradiction fun hn => h m e (by omega) hr hde
    else .inr fun _ ⟨⟨e, hr, hde⟩, _⟩ => no_run hR h hc _ e hr hde
termination_by (cells g).length ^ (start g).length - b

/-- The same with a search that finds the fewest steps when that is at most `b`, so `b` may grow faster. -/
def outer2 {R : List Pos → List Pos → Prop} (g : Grid) (hR : ∀ s t, R s t → (∀ p ∈ s, p ∈ cells g) → t.length = s.length ∧ ∀ p ∈ t, p ∈ cells g)
    (inner : (b : Nat) → PSum {n // MinRun R g n} (∀ m e, m ≤ b → Run R (start g) m e → ¬ Done g e))
    (b : Nat) : PSum {n // MinRun R g n} (∀ n, ¬ MinRun R g n) :=
  match inner b with
  | .inl r => .inl r
  | .inr h =>
    if hc : b < (cells g).length ^ (start g).length then outer2 g hR inner (b + b / 16 + 1)
    else .inr fun _ ⟨⟨e, hr, hde⟩, _⟩ => no_run hR h hc _ e hr hde
termination_by (cells g).length ^ (start g).length - b

theorem move_ok {g s t} (h : Move g s t) (hs : ∀ p ∈ s, p ∈ cells g) : t.length = s.length ∧ ∀ p ∈ t, p ∈ cells g := by
  refine ⟨?_, move_cells h hs⟩; obtain ⟨i, hi, d, -, -, -, rfl⟩ := h; simp

def dists (g : Grid) : {D : Dist // ZeroAt g D ∧ Lip g D []} :=
  relax g ∅ (cells g) (fun p hp => by simp [val, hp]) fun p hp hq => absurd hp hq

/-! Part 2. The farthest robot's distance drops by at most one per broadcast. A breadth-first search,
layer by layer, keeps only positions that could still finish within `b`. -/

def hmax (g : Grid) (D : Dist) : List Pos → Nat
  | [] => 0
  | p :: s => max (val g D p) (hmax g D s)

theorem le_hmax {g D} : ∀ {s p}, p ∈ s → val g D p ≤ hmax g D s
  | _ :: _, _, .head _ => Nat.le_max_left _ _
  | _ :: _, _, .tail _ h => Nat.le_trans (le_hmax h) (Nat.le_max_right _ _)

theorem hmax_le {g D k} : ∀ {s}, (∀ p ∈ s, val g D p ≤ k) → hmax g D s ≤ k
  | [], _ => Nat.zero_le _
  | _ :: _, h => Nat.max_le.2 ⟨h _ (by simp), hmax_le fun p hp => h p (by simp [hp])⟩

theorem push_ok {g s t} (h : Bcast g s t) (hs : ∀ p ∈ s, p ∈ cells g) : t.length = s.length ∧ ∀ p ∈ t, p ∈ cells g := by
  obtain ⟨d, -, rfl⟩ := h; refine ⟨by simp [push], fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; split
  · exact cell_iff.2 (by simp_all)
  · exact hs q hq

theorem lower2 {g D} (hz : ZeroAt g D) (hl : Lip g D []) {s m e} (h : Run (Bcast g) s m e) (hd : Done g e)
    (hs : ∀ p ∈ s, p ∈ cells g) : hmax g D s ≤ m := by
  induction h with
  | nil => exact hmax_le fun p hp => Nat.le_of_eq (hz p (hd.2 p hp))
  | @cons s t n e hb _ ih =>
    have := ih hd (push_ok hb hs).2
    obtain ⟨d, hd', rfl⟩ := hb
    refine hmax_le fun p hp => ?_
    have hq := le_hmax (g := g) (D := D) (List.mem_map_of_mem (f := fun p => if isOpen g (mv p d) ∧ mv p d ∉ s then mv p d else p) hp)
    split at hq
    · have := hl p (hs p hp) (by simp) d hd' (by simp_all); simp only [push] at *; omega
    · simp only [push] at *; omega

theorem Run.snoc {α R} {x y z : α} {n} (h : Run R x n y) (h' : R y z) : Run R x (n + 1) z := by
  induction h with
  | nil => exact .cons h' (.nil _)
  | cons hr _ ih => exact .cons hr (ih h')

theorem Run.unsnoc {α R} {x z : α} : ∀ {n}, Run R x (n + 1) z → ∃ y, Run R x n y ∧ R y z
  | 0, .cons hr (.nil _) => ⟨x, .nil _, hr⟩
  | _ + 1, .cons hr h => let ⟨y, h1, h2⟩ := Run.unsnoc h; ⟨y, .cons hr h1, h2⟩

/-- `l` without repeats and without anything in `S`. -/
def uniq {α} [BEq α] [Hashable α] (S : Std.HashSet α) : List α → List α
  | [] => []
  | x :: xs => if S.contains x then uniq S xs else x :: uniq (S.insert x) xs

theorem mem_uniq {α} [BEq α] [Hashable α] [LawfulBEq α] : ∀ (S : Std.HashSet α) (l : List α) x, x ∈ uniq S l ↔ x ∈ l ∧ x ∉ S
  | S, [], x => by simp [uniq]
  | S, y :: l, x => by
    unfold uniq; split
    · rename_i h; rw [mem_uniq S l x]; have := Std.HashSet.contains_iff_mem.1 h
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
      · rintro ⟨h1, h2⟩; rcases List.mem_cons.1 h1 with rfl | h1
        · exact absurd this h2
        · exact ⟨h1, h2⟩
    · rename_i h; simp only [List.mem_cons, mem_uniq (S.insert y) l x, Std.HashSet.mem_insert, beq_iff_eq]
      have : y ∉ S := fun m => h (Std.HashSet.contains_iff_mem.2 m)
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨.inl rfl, this⟩
        · exact ⟨.inr h1, fun m => h2 (.inr m)⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact .inl rfl
        · by_cases e : x = y
          · exact .inl e
          · exact .inr ⟨h1, fun m => m.elim (fun e' => e e'.symm) h2⟩

theorem mem_ins_all {α} [BEq α] [Hashable α] [LawfulBEq α] :
    ∀ (l : List α) (S : Std.HashSet α) x, x ∈ l.foldl (·.insert ·) S ↔ x ∈ S ∨ x ∈ l
  | [], S, x => by simp
  | y :: l, S, x => by
    simp only [List.foldl_cons, mem_ins_all l, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons]
    constructor
    · rintro ((rfl | h) | h)
      · exact .inr (.inl rfl)
      · exact .inl h
      · exact .inr (.inr h)
    · rintro (h | rfl | h)
      · exact .inl (.inr h)
      · exact .inl (.inl rfl)
      · exact .inr h

/-- Layer `k`: the positions first reached after `k` broadcasts that could still finish within `b`
(`vis`: everything reached so far). -/
def layers (g : Grid) (D : Dist) (hz : ZeroAt g D) (hl : Lip g D []) (b k : Nat) (L : List (List Pos))
    (vis : Std.HashSet (List Pos))
    (hL : ∀ x ∈ L, Run (Bcast g) (start g) k x ∧ ∀ p ∈ x, p ∈ cells g)
    (hV : ∀ x ∈ vis, ∃ j ≤ k, Run (Bcast g) (start g) j x)
    (hC : ∀ x, Run (Bcast g) (start g) k x → (∀ j < k, ¬ Run (Bcast g) (start g) j x) →
      (∃ m e, Run (Bcast g) x m e ∧ Done g e ∧ k + m ≤ b) → x ∈ L)
    (hN : ∀ m e, m < k → Run (Bcast g) (start g) m e → ¬ Done g e) :
    PSum {n // MinRun (Bcast g) g n} (∀ m e, m ≤ b → Run (Bcast g) (start g) m e → ¬ Done g e) :=
  if hk : b < k then .inr fun m e hm => hN m e (by omega) else
  match hf : L.find? (fun x => decide (Done g x)) with
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have hd : Done g x := by have := List.find?_some hf; simpa only [decide_eq_true_eq] using this
    .inl ⟨k, ⟨x, (hL x hx).1, hd⟩, fun m e hr hde => Classical.byContradiction fun hn => hN m e (by omega) hr hde⟩
  | none =>
    have hN' : ∀ m e, m < k + 1 → Run (Bcast g) (start g) m e → ¬ Done g e := fun m e hm hr hde => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · exact hN m e hm hr hde
      · have := List.find?_eq_none.1 hf e (hC e hr (fun j hj hr' => hN j e hj hr' hde) ⟨0, e, .nil _, hde, by omega⟩)
        simp_all
    let next := (uniq ∅ ((L.flatMap fun x => dirs.map (push g x)).filter fun t => k + 1 + hmax g D t ≤ b)).filter
      fun t => !vis.contains t
    have hnext : ∀ t ∈ next, Run (Bcast g) (start g) (k + 1) t ∧ ∀ p ∈ t, p ∈ cells g := fun t ht => by
      obtain ⟨ht, -⟩ := (mem_uniq _ _ _).1 (List.mem_filter.1 ht).1; simp only [List.mem_filter, List.mem_flatMap, List.mem_map] at ht
      obtain ⟨⟨x, hx, d, hd, rfl⟩, -⟩ := ht
      exact ⟨(hL x hx).1.snoc ⟨d, hd, rfl⟩, (push_ok ⟨d, hd, rfl⟩ (hL x hx).2).2⟩
    layers g D hz hl b (k + 1) next (next.foldl (·.insert ·) vis) hnext
      (fun x hx => by
        rcases (mem_ins_all _ _ _).1 hx with hx | hx
        · obtain ⟨j, hj, hr⟩ := hV x hx; exact ⟨j, by omega, hr⟩
        · exact ⟨k + 1, Nat.le_refl _, (hnext x hx).1⟩)
      (fun t ht hfirst ⟨m, e, hr, hde, hmb⟩ => by
        obtain ⟨x, hx, hb⟩ := ht.unsnoc
        have hxL := hC x hx (fun j hj hr' => hfirst (j + 1) (by omega) (hr'.snoc hb)) ⟨m + 1, e, .cons hb hr, hde, by omega⟩
        have := lower2 hz hl hr hde (push_ok hb (hL x hxL).2).2
        have hnv : t ∉ vis := fun hv => by
          obtain ⟨j, hj, hr'⟩ := hV t hv; exact hfirst j (by omega) hr'
        obtain ⟨d, hd, rfl⟩ := hb
        refine List.mem_filter.2 ⟨(mem_uniq _ _ _).2 ⟨List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨x, hxL, List.mem_map.2 ⟨d, hd, rfl⟩⟩,
          by simp; omega⟩, Std.HashSet.not_mem_empty⟩, ?_⟩
        simpa [Std.HashSet.contains_iff_mem] using hnv)
      hN'
termination_by b + 1 - k

/-- The fewest instructions for one region, or proof that the robots can't all be sheltered. -/
def solveR (g : Grid) : PSum {n // MinRun (Move g) g n} (∀ n, ¬ MinRun (Move g) g n) :=
  let ⟨D, hz, hl⟩ := dists g
  outer g (fun _ _ => move_ok) (fun b => dfs g D hz hl b (start g) (start_cells g)) (hsum g D (start g))
    fun _ _ hr hde => lower hz hl hr hde (start_cells g)

def solveR2 (g : Grid) : PSum {n // MinRun (Bcast g) g n} (∀ n, ¬ MinRun (Bcast g) g n) :=
  let ⟨D, hz, hl⟩ := dists g
  outer2 g (fun _ _ => push_ok)
    (fun b => layers g D hz hl b 0 [start g] ((∅ : Std.HashSet (List Pos)).insert (start g))
      (fun x hx => by simp at hx; subst hx; exact ⟨.nil _, start_cells g⟩)
      (fun x hx => by
        rw [Std.HashSet.mem_insert] at hx; rcases hx with hx | hx
        · simp at hx; subst hx; exact ⟨0, Nat.le_refl _, .nil _⟩
        · exact absurd hx Std.HashSet.not_mem_empty)
      (fun x hx _ _ => by cases hx; simp) (fun _ _ h => absurd h (Nat.not_lt_zero _)))
    (hmax g D (start g))

def solve {R : Grid → List Pos → List Pos → Prop} (f : ∀ g, PSum {n // MinRun (R g) g n} (∀ n, ¬ MinRun (R g) g n)) :
    (gs : List Grid) → PSum {v // ProdOf R gs v} (∀ v, ¬ ProdOf R gs v)
  | [] => .inl ⟨1, rfl⟩
  | g :: gs => match f g, solve f gs with
    | .inl ⟨n, hn⟩, .inl ⟨w, hw⟩ => .inl ⟨n * w, n, w, hn, hw, rfl⟩
    | .inr h, _ => .inr fun _ ⟨n, _, hn, _⟩ => h n hn
    | _, .inr h => .inr fun _ ⟨_, w, _, hw, _⟩ => h w hw

def show' {R : Grid → List Pos → List Pos → Prop} {gs} : PSum {v // ProdOf R gs v} (∀ v, ¬ ProdOf R gs v) → String
  | .inl ⟨v, _⟩ => toString v
  | .inr _ => "none"

def answer (s : String) : String := s!"{show' (solve solveR (parse s))} {show' (solve solveR2 (parse s))}"

def ex := "###################\n#@#...#@....#@....#\n#.#.#.#.###.#.#####\n#...#.#.#.#.#.#...#\n#.#####.#.#.#.#.#.#\n#....S#...#S#...#S#\n###################\n\n#########################\n#@..#.#@....#@..#.#@....#\n#.###.#.#####.#.#.#####.#\n#.....#.#...#.#.#.#.#...#\n#####.#.#.###.###.#.#.###\n#....S#....S#....S#....S#\n#########################\n\n#########################\n#@..#...#@....#.#@......#\n#.#.#.#.#.#####.#.#.#####\n#.#...#.#.#.....#.#.....#\n#.#######.#.###.#.#####.#\n#...#...#.#...#.#.#...#.#\n#.#.#.###.###.#.#.###.#.#\n#.#....S#.....#S#...#..S#\n#########################"
#guard answer ex == "48384 11424"

def main : IO Unit := do
  IO.println (answer (← IO.FS.readFile "day10/10.txt"))
