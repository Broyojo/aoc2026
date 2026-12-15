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

/-! A run inside a finite list of states can be shortened to at most as many steps as the list has entries. -/

/-- Steps of `R` that start inside `U`. -/
abbrev In {α} (R : α → α → Prop) (U : List α) (x y : α) : Prop := x ∈ U ∧ R x y

theorem Run.imp {α} {R S : α → α → Prop} (hS : ∀ {x y}, R x y → S x y) : ∀ {x n z}, Run R x n z → Run S x n z
  | _, _, _, .nil _ => .nil _
  | _, _, _, .cons hr h => .cons (hS hr) (h.imp hS)

/-- Either no step of the run starts at `x`, or a step `x → y` is followed by a tail where none does. -/
theorem last_visit {α} [DecidableEq α] {R} {U : List α} (x : α) {w n z} (h : Run (In R U) w n z) :
    Run (In R (U.erase x)) w n z ∨ ∃ y k, R x y ∧ Run (In R (U.erase x)) y k z := by
  induction h with
  | nil => exact .inl (.nil _)
  | @cons w y n z hr _ ih =>
    exact if e : w = x then .inr (ih.elim (⟨y, n, e ▸ hr.2, ·⟩) id) else ih.imp (.cons ⟨(List.mem_erase_of_ne e).2 hr.1, hr.2⟩) id

theorem short {α} [DecidableEq α] {R} : ∀ (U : List α) {x n z}, Run (In R U) x n z → ∃ m ≤ U.length, Run (In R U) x m z
  | _, _, _, _, .nil _ => ⟨0, Nat.zero_le _, .nil _⟩
  | U, x, _, _, .cons hr h' => by
    have hl := List.length_erase_of_mem hr.1; have := List.length_pos_of_mem hr.1
    obtain ⟨y, k, hy, h''⟩ := (last_visit x h').elim (⟨_, _, hr.2, ·⟩) id
    obtain ⟨m, hm, h'''⟩ := short (U.erase x) h''
    exact ⟨m + 1, by omega, .cons ⟨hr.1, hy⟩ (h'''.imp fun h => ⟨List.mem_of_mem_erase h.1, h.2⟩)⟩
termination_by U => U.length
decreasing_by all_goals omega

/-- All lists of `n` entries from `C`. -/
def tuples {α} (C : List α) : Nat → List (List α)
  | 0 => [[]]
  | n + 1 => C.flatMap fun c => (tuples C n).map (c :: ·)

theorem mem_tuples {α} (C : List α) : ∀ n l, l ∈ tuples C n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ C
  | 0, l => by cases l <;> simp [tuples]
  | n + 1, l => by cases l <;> simp [tuples, mem_tuples C n]; grind

theorem length_tuples {α} (C : List α) : ∀ n, (tuples C n).length = C.length ^ n
  | 0 => rfl
  | n + 1 => by simp [tuples, length_tuples C n, List.map_const', List.sum_replicate_nat, Nat.pow_succ, Nat.mul_comm]

/-! Lower bounds: `val` drops by at most one per step and is 0 on shelters. -/

abbrev cells (g : Grid) := g.cells (· != '#')
abbrev Cs (g : Grid) (s : List Pos) : Prop := ∀ p ∈ s, p ∈ cells g
abbrev Dist := Std.HashMap Pos Nat

def val (g : Grid) (D : Dist) (p : Pos) : Nat := if g.getI? p = some 'S' then 0 else D.getD p 1000000

theorem cell_iff {g p} : p ∈ cells g ↔ isOpen g p = true := Grid.mem_cells ..

theorem val_ins {g D p x q} (h : 0 < val g D p) : val g (D.insert p x) q = if p = q then x else val g D q := by
  unfold val at *; by_cases p = q <;> split at h <;> simp_all [Std.HashMap.getD_insert]

/-- `val` rises by at most one along each step `(p, d)` not in the worklist `q`. -/
def Lip (g : Grid) (D : Dist) (q : List (Pos × Pos)) : Prop :=
  ∀ p ∈ cells g, ∀ d ∈ dirs, (p, d) ∉ q → isOpen g (mv p d) → val g D (mv p d) ≤ val g D p + 1

theorem lip {g D p d} (hl : Lip g D []) (hp : p ∈ cells g) (hd : d ∈ dirs) (ho : isOpen g (mv p d)) :
    val g D p ≤ val g D (mv p d) + 1 := by have := hl _ (cell_iff.2 ho) (-d.1, -d.2); simp [dirs, mv, cell_iff] at *; grind

theorem sum_lt {α} (f h : α → Nat) : ∀ l : List α, (∀ x ∈ l, f x ≤ h x) →
    (l.map f).sum ≤ (l.map h).sum ∧ ((∃ x ∈ l, f x < h x) → (l.map f).sum < (l.map h).sum)
  | [], _ => by simp
  | a :: l, H => by
    have ⟨h1, h2⟩ := sum_lt f h l fun y hy => H y (by simp [hy]); have := H a (by simp)
    simp only [List.map_cons, List.sum_cons, List.mem_cons, exists_eq_or_imp]
    exact ⟨by omega, fun | .inl _ => by omega | .inr e => by have := h2 e; omega⟩

/-- Lower `val` along steps from the worklist until none can be lowered (a breadth-first search, as relaxation). -/
def relax (g : Grid) (D : Dist) : (q : List (Pos × Pos)) → Lip g D q → {D : Dist // Lip g D []}
  | [], hl => ⟨D, hl⟩
  | (p, d) :: q, hl =>
    if h : isOpen g (mv p d) ∧ val g D p + 1 < val g D (mv p d) then
      relax g (D.insert (mv p d) (val g D p + 1)) (dirs.map (mv p d, ·) ++ (p, d) :: q)
        fun r hr d' hd' hq ho => by
          have := hl r hr d' hd' (by simp_all) ho
          rw [val_ins (by omega), val_ins (by omega)]; grind
    else relax g D q fun r hr d' hd' hq ho => by have := hl r hr d' hd'; grind
termination_by q => (((cells g).map (val g D)).sum, q.length)
decreasing_by
  · exact Prod.Lex.left _ _ ((sum_lt _ _ _ fun r _ => by rw [val_ins (by omega)]; split <;> (subst_vars; omega)).2
      ⟨mv p d, cell_iff.2 h.1, by rw [val_ins (by omega)]; simp [h.2]⟩)
  · exact Prod.Lex.right _ (by simp)

def dists (g : Grid) : {D : Dist // Lip g D []} :=
  relax g ∅ ((cells g).flatMap fun p => dirs.map (p, ·)) fun p hp _ hd hq => absurd (List.mem_flatMap.2 ⟨p, hp, List.mem_map_of_mem hd⟩) hq

/-- Every step of `R` keeps the robots, on open tiles. -/
abbrev Pres (R : List Pos → List Pos → Prop) (g : Grid) := ∀ s t, R s t → Cs g s → t.length = s.length ∧ Cs g t

/-- `H s` is at most the number of instructions any run from `s` needs. -/
abbrev Lower (R : List Pos → List Pos → Prop) (g : Grid) (H : List Pos → Nat) :=
  ∀ s m e, Run R s m e → Done g e → Cs g s → H s ≤ m

theorem lower {R g H} (hR : Pres R g) (h0 : ∀ e, Done g e → H e = 0) (h1 : ∀ s t, R s t → Cs g s → H s ≤ H t + 1) :
    Lower R g H
  | _, _, _, .nil _, hd, _ => Nat.le_of_eq (h0 _ hd)
  | _, _, _, .cons hr h, hd, hs => by have := lower hR h0 h1 _ _ _ h hd (hR _ _ hr hs).2; have := h1 _ _ hr hs; omega

theorem move_ok {g} : Pres (Move g) g := fun s t h hs => by
  obtain ⟨i, hi, d, -, ho, -, rfl⟩ := h
  exact ⟨by simp, fun p hp => (List.mem_or_eq_of_mem_set hp).elim (hs p) fun e => e ▸ cell_iff.2 ho⟩

theorem push_ok {g} : Pres (Bcast g) g := fun s t h hs => by
  obtain ⟨d, -, rfl⟩ := h; simp only [push, Cs, cell_iff] at *; refine ⟨by simp, ?_⟩; simp; grind

/-! Part 1: the total distance of the robots drops by at most one per instruction. -/

theorem sum_set {α} (f : α → Nat) : ∀ (l : List α) i (h : i < l.length) a,
    ((l.set i a).map f).sum + f l[i] = (l.map f).sum + f a
  | [], _, h, _ => by simp at h
  | x :: l, 0, _, a => by simp; omega
  | x :: l, i + 1, h, a => by have := sum_set f l i (by simpa using h) a; simp at this ⊢; omega

theorem lower1 {g D} (hl : Lip g D []) : Lower (Move g) g fun s => (s.map (val g D)).sum :=
  lower move_ok (fun e hd => List.sum_eq_zero_iff_forall_eq_nat.2 (by simp_all [val]))
    fun s t h hs => by
      obtain ⟨i, hi, d, hd, ho, -, rfl⟩ := h
      have := sum_set (val g D) s i hi (mv s[i] d); have := lip hl (hs _ (List.getElem_mem hi)) hd ho; omega

/-! Depth-first search for runs of at most `b` instructions, cut off by the lower bound. -/

/-- A run of at most `b` steps of `R` from `s` that gets everyone sheltered, or proof there is none. -/
abbrev Search (R : List Pos → List Pos → Prop) (g : Grid) (s : List Pos) (b : Nat) :=
  PSum {r : Nat × List Pos // r.1 ≤ b ∧ Run R s r.1 r.2 ∧ Done g r.2} (∀ m e, m ≤ b → Run R s m e → ¬ Done g e)

def moves (g : Grid) (s : List Pos) : List (List Pos) :=
  (List.finRange s.length).flatMap fun (i : Fin _) => dirs.filterMap fun d =>
    if isOpen g (mv s[i] d) ∧ mv s[i] d ∉ s then some (s.set i (mv s[i] d)) else none

theorem mem_moves {g s t} : t ∈ moves g s ↔ Move g s t := by
  simp only [moves, List.mem_flatMap, List.mem_finRange, List.mem_filterMap, Option.ite_none_right_eq_some, Move]
  exact ⟨fun ⟨i, _, d, hd, h, e⟩ => ⟨i, i.2, d, hd, by simp_all⟩, fun ⟨i, hi, d, hd, h⟩ => ⟨⟨i, hi⟩, trivial, d, hd, by simp_all⟩⟩

/-- The first `t` in `ts` for which `f` succeeds, or proof that it fails on all. -/
def firstOf {α} {A : α → Type} {B : α → Prop} : (ts : List α) → ((t : α) → t ∈ ts → PSum (A t) (B t)) →
    PSum ((t : α) ×' t ∈ ts ×' A t) (∀ t ∈ ts, B t)
  | [], _ => .inr (by simp)
  | t :: ts, f => match f t (by simp) with
    | .inl a => .inl ⟨t, by simp, a⟩
    | .inr b => match firstOf ts fun u hu => f u (by simp [hu]) with
      | .inl ⟨u, hu, a⟩ => .inl ⟨u, by simp [hu], a⟩
      | .inr h => .inr fun u hu => (List.mem_cons.1 hu).elim (· ▸ b) (h u)

def dfs (g : Grid) (H : List Pos → Nat) (hH : Lower (Move g) g H) (b : Nat) (s : List Pos) (hs : Cs g s) :
    Search (Move g) g s b :=
  if hd : Done g s then .inl ⟨(0, s), Nat.zero_le _, .nil _, hd⟩ else
  if hh : b = 0 ∨ b < H s then .inr fun m e hm hr hde => by
    have := hH _ _ _ hr hde hs; cases hr with | nil => exact hd hde | cons => omega
  else match firstOf (moves g s) fun t ht => dfs g H hH (b - 1) t (move_ok _ _ (mem_moves.1 ht) hs).2 with
    | .inl ⟨t, ht, ⟨(m, e), hm, hr, hde⟩⟩ => .inl ⟨(m + 1, e), by omega, .cons (mem_moves.1 ht) hr, hde⟩
    | .inr h => .inr fun m e hm hr hde => match hr with
      | .nil _ => hd hde | .cons hmv hr => h _ (mem_moves.2 hmv) _ e (by omega) hr hde

theorem start_cells (g : Grid) : Cs g (start g) := fun p hp => by
  simp only [start, Grid.mem_cells] at hp ⊢; revert hp; cases g.getI? p <;> simp_all

/-- Given a run of `m` steps, search for shorter ones until there are none. -/
def descend {R g} (inner : (b : Nat) → PSum {n // MinRun R g n} (Search R g (start g) b)) :
    ∀ m e, Run R (start g) m e → Done g e → {n // MinRun R g n}
  | 0, e, hr, hde => ⟨0, ⟨e, hr, hde⟩, fun _ _ _ _ => Nat.zero_le _⟩
  | m + 1, e, hr, hde => match inner m with
    | .inl r => r
    | .inr (.inl ⟨(m', e'), _, hr', hde'⟩) => descend inner m' e' hr' hde'
    | .inr (.inr h) => ⟨m + 1, ⟨e, hr, hde⟩, fun m' e' hr' hde' => Nat.lt_of_not_le fun hle => h m' e' hle hr' hde'⟩

/-- Search with growing bounds `b` (`inner` may find a run it knows is shortest). Past the number of
possible positions, a run that gets everyone sheltered could be cut shorter, so there is none. -/
def outer {R} (g : Grid) (hR : Pres R g) (inner : (b : Nat) → PSum {n // MinRun R g n} (Search R g (start g) b)) (b : Nat) :
    PSum {n // MinRun R g n} (∀ n, ¬ MinRun R g n) :=
  match inner b with
  | .inl r => .inl r
  | .inr (.inl ⟨(m, e), _, hr, hde⟩) => .inl (descend inner m e hr hde)
  | .inr (.inr h) =>
    if hc : b < (cells g).length ^ (start g).length then outer g hR inner (b + b / 16 + 1)
    else .inr fun _ ⟨⟨e, hr, hde⟩, _⟩ => by
      let U := tuples (cells g) (start g).length
      have inU : ∀ {s m e}, s ∈ U → Run R s m e → Run (In R U) s m e := fun hs hr => by
        induction hr with
        | nil => exact .nil _
        | @cons s t n e hm _ ih => have := hR s t hm; exact .cons ⟨hs, hm⟩ (ih (by grind [mem_tuples]))
      obtain ⟨m, hm, hr'⟩ := short U (inU ((mem_tuples _ _ _).2 ⟨rfl, start_cells g⟩) hr)
      rw [length_tuples] at hm; exact h m e (by omega) (hr'.imp And.right) hde
termination_by (cells g).length ^ (start g).length - b

/-! Part 2. The farthest robot's distance drops by at most one per broadcast. A breadth-first search,
layer by layer, keeps only positions that could still finish within `b`. -/

def hmax (g : Grid) (D : Dist) (s : List Pos) : Nat := (s.map (val g D)).foldr max 0

theorem hmax_le {g D k s} : hmax g D s ≤ k ↔ ∀ p ∈ s, val g D p ≤ k := by
  induction s <;> simp_all [hmax, Nat.max_le]

theorem lower2 {g D} (hl : Lip g D []) : Lower (Bcast g) g (hmax g D) :=
  lower push_ok (fun e hd => Nat.le_zero.1 (hmax_le.2 fun p hp => by simp [val, hd.2 p hp]))
    fun s t h hs => by
      obtain ⟨d, hd, rfl⟩ := h; refine hmax_le.2 fun p hp => ?_
      have hq := hmax_le.1 (Nat.le_refl (hmax g D (push g s d))) _ (List.mem_map_of_mem hp)
      split at hq <;> first | omega | (have := lip hl (hs p hp) hd (by simp_all); omega)

theorem Run.snoc {α R} {x y z : α} : ∀ {n}, Run R x n y → R y z → Run R x (n + 1) z
  | _, .nil _, h' => .cons h' (.nil _)
  | _, .cons hr h, h' => .cons hr (h.snoc h')

theorem Run.unsnoc {α R} {x z : α} : ∀ {n}, Run R x (n + 1) z → ∃ y, Run R x n y ∧ R y z
  | 0, .cons hr (.nil _) => ⟨x, .nil _, hr⟩
  | _ + 1, .cons hr h => let ⟨y, h1, h2⟩ := Run.unsnoc h; ⟨y, .cons hr h1, h2⟩

/-- Layer `k`: the positions first reached after `k` broadcasts that could still finish within `b`
(`vis`: everything reached so far). -/
def layers (g : Grid) (H : List Pos → Nat) (hH : Lower (Bcast g) g H) (b k : Nat) (L : List (List Pos))
    (vis : Std.HashSet (List Pos)) (hL : ∀ x ∈ L, Run (Bcast g) (start g) k x ∧ Cs g x)
    (hV : ∀ x ∈ vis, ∃ j ≤ k, Run (Bcast g) (start g) j x)
    (hC : ∀ x, Run (Bcast g) (start g) k x → (∀ j < k, ¬ Run (Bcast g) (start g) j x) →
      (∃ m e, Run (Bcast g) x m e ∧ Done g e ∧ k + m ≤ b) → x ∈ L)
    (hN : ∀ m e, m < k → Run (Bcast g) (start g) m e → ¬ Done g e) : PSum {n // MinRun (Bcast g) g n} (Search (Bcast g) g (start g) b) :=
  if hk : b < k then .inr (.inr fun m e hm => hN m e (by omega)) else
  match hf : L.find? (fun x => decide (Done g x)) with
  | some x => .inl ⟨k, ⟨x, (hL x (List.mem_of_find?_eq_some hf)).1, by simpa only [decide_eq_true_eq] using List.find?_some hf⟩,
    fun m e hr hde => Nat.le_of_not_lt fun hm => hN m e hm hr hde⟩
  | none =>
    let next := (Std.HashSet.ofList ((L.flatMap fun x => dirs.map (push g x)).filter
      fun t => !vis.contains t && k + 1 + H t ≤ b)).toList
    have hmem : ∀ t, t ∈ next ↔ (∃ x ∈ L, ∃ d ∈ dirs, push g x d = t) ∧ t ∉ vis ∧ k + 1 + H t ≤ b := by simp [next]
    have hnext : ∀ t ∈ next, Run (Bcast g) (start g) (k + 1) t ∧ Cs g t := fun t ht => by
      obtain ⟨⟨x, hx, d, hd, rfl⟩, -⟩ := (hmem t).1 ht; exact ⟨(hL x hx).1.snoc ⟨d, hd, rfl⟩, (push_ok _ _ ⟨d, hd, rfl⟩ (hL x hx).2).2⟩
    layers g H hH b (k + 1) next (vis.insertMany next) hnext
      (fun x hx => (Std.HashSet.mem_insertMany_list.1 hx).elim (fun hx => let ⟨j, hj, hr⟩ := hV x hx; ⟨j, by omega, hr⟩)
        fun hx => ⟨k + 1, Nat.le_refl _, (hnext x (List.contains_iff_mem.1 hx)).1⟩)
      (fun t ht hfirst ⟨m, e, hr, hde, hmb⟩ => by
        obtain ⟨x, hx, hb⟩ := ht.unsnoc
        have hxL := hC x hx (fun j hj hr' => hfirst (j + 1) (by omega) (hr'.snoc hb)) ⟨m + 1, e, .cons hb hr, hde, by omega⟩
        have := hH _ _ _ hr hde (push_ok _ _ hb (hL x hxL).2).2
        obtain ⟨d, hd, rfl⟩ := hb
        exact (hmem _).2 ⟨⟨x, hxL, d, hd, rfl⟩, fun hv => let ⟨j, hj, hr'⟩ := hV _ hv; hfirst j (by omega) hr', by omega⟩)
      fun m e hm hr hde => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm)).elim (hN m e · hr hde) fun h => by
        subst h
        exact List.find?_eq_none.1 hf e (hC e hr (fun j hj hr' => hN j e hj hr' hde) ⟨0, e, .nil _, hde, by omega⟩) (decide_eq_true hde)
termination_by b + 1 - k

/-- The fewest instructions for one region, or proof that the robots can't all be sheltered. -/
def solveR (g : Grid) : PSum {n // MinRun (Move g) g n} (∀ n, ¬ MinRun (Move g) g n) :=
  let ⟨_, hl⟩ := dists g
  outer g move_ok (fun b => .inr (dfs g _ (lower1 hl) b (start g) (start_cells g))) 0

def solveR2 (g : Grid) : PSum {n // MinRun (Bcast g) g n} (∀ n, ¬ MinRun (Bcast g) g n) :=
  let ⟨D, hl⟩ := dists g
  outer g push_ok (fun b => layers g _ (lower2 hl) b 0 [start g] {start g}
    (fun x hx => by cases List.mem_singleton.1 hx; exact ⟨.nil _, start_cells g⟩)
    (fun _ h => ⟨0, Nat.le_refl _, by simp at h; exact h ▸ .nil _⟩) (fun x hx _ _ => by cases hx; simp)
    fun _ _ h => absurd h (Nat.not_lt_zero _)) (hmax g D (start g))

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
