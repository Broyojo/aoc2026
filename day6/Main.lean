import Aoc
open Aoc

/-! Day 6: the manual lists the wires of a square grid of lights. Part 1: the light in the middle.
Part 2: where light `t` is once lights 1, 2, 3 are put at given points (turning and flipping the grid).
Spec: `parse`, `Adj`, `dist`, `Placed`, `IsMiddle`, `IsAt`, and the types of `solve1`, `solve2`. -/

abbrev Graph := List (Nat × List Nat)

/-- Each line `a-b,c,…`: light `a` and the lights it is wired to. -/
def parse (s : String) : Graph := (s.splitOn "\n").filterMap fun l =>
  match l.splitOn "-" with
  | [a, bs] => do some (← a.toNat?, ← (bs.splitOn ",").mapM String.toNat?)
  | _ => none

/-- The lights: every ID in the manual. -/
def ids (G : Graph) : List Nat := G.flatMap fun e => e.1 :: e.2

/-- `u` and `v` are wired together (the manual lists it either way round). -/
def Adj (G : Graph) (u v : Nat) : Prop := ∃ e ∈ G, (e.1 = u ∧ v ∈ e.2) ∨ (e.1 = v ∧ u ∈ e.2)

/-- Steps from `p` to `q` on the grid (no diagonals). -/
def dist (p q : Int × Int) : Nat := (p.1 - q.1).natAbs + (p.2 - q.2).natAbs

/-- `p` is in the `k × k` square whose lowest corner is `(x, y)`. -/
abbrev InSq (x y k : Int) (p : Int × Int) : Prop := x ≤ p.1 ∧ p.1 < x + k ∧ y ≤ p.2 ∧ p.2 < y + k

/-- `pos` puts one light on each point of that square, and lights are wired exactly when one step apart. -/
def Placed (G : Graph) (x y k : Int) (pos : Nat → Int × Int) : Prop :=
  (∀ v ∈ ids G, InSq x y k (pos v)) ∧ (∀ u ∈ ids G, ∀ v ∈ ids G, pos u = pos v → u = v) ∧
  (∀ p, InSq x y k p → ∃ v ∈ ids G, pos v = p) ∧ (∀ u ∈ ids G, ∀ v ∈ ids G, Adj G u v ↔ dist (pos u) (pos v) = 1)

/-- Part 1: light `m` is in the middle of the grid. -/
def IsMiddle (G : Graph) (m : Nat) : Prop :=
  m ∈ ids G ∧ ∃ x y k pos, Placed G x y k pos ∧ k % 2 = 1 ∧ pos m = (x + k / 2, y + k / 2)

/-- Part 2: with lights 1, 2, 3 at `A1, A2, A3`, light `t` is at `a`. -/
def IsAt (G : Graph) (A1 A2 A3 : Int × Int) (t : Nat) (a : Int × Int) : Prop :=
  t ∈ ids G ∧ 1 ∈ ids G ∧ 2 ∈ ids G ∧ 3 ∈ ids G ∧
  ∃ x y k pos, Placed G x y k pos ∧ pos 1 = A1 ∧ pos 2 = A2 ∧ pos 3 = A3 ∧ pos t = a

/-- `A1, A2, A3` are not all on one row, column or diagonal (else part 2 could have two answers). -/
abbrev Spread (A1 A2 A3 : Int × Int) : Prop :=
  ¬(A1.1 = A2.1 ∧ A1.1 = A3.1) ∧ ¬(A1.2 = A2.2 ∧ A1.2 = A3.2) ∧
  ¬(A1.1 - A1.2 = A2.1 - A2.2 ∧ A1.1 - A1.2 = A3.1 - A3.2) ∧ ¬(A1.1 + A1.2 = A2.1 + A2.2 ∧ A1.1 + A1.2 = A3.1 + A3.2)

/-! Neighbours: a light has as many as its point has inside the square. -/

def nbrs (G : Graph) (v : Nat) : List Nat :=
  G.flatMap fun e => (if e.1 = v then e.2 else []) ++ (if v ∈ e.2 then [e.1] else [])

theorem mem_nbrs {G v u} : u ∈ nbrs G v ↔ Adj G v u := by
  simp only [nbrs, Adj, List.mem_flatMap, List.mem_append]; grind

theorem mem_ids_of_adj {G u v} (h : Adj G u v) : u ∈ ids G ∧ v ∈ ids G := by
  obtain ⟨e, he, h⟩ := h; simp only [ids, List.mem_flatMap, List.mem_cons]; grind

def around (p : Int × Int) : List (Int × Int) := [(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)]

theorem deg_eq {G x y k pos v} (hP : Placed G x y k pos) (hv : v ∈ ids G) :
    (dedup (nbrs G v)).length = ((around (pos v)).filter fun q => decide (InSq x y k q)).length := by
  obtain ⟨hin, hi, ho, ha⟩ := hP
  have memL : ∀ u, u ∈ dedup (nbrs G v) ↔ Adj G v u := by simp [(dedup_spec _).2, mem_nbrs]
  rw [← List.length_map (f := pos)]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun ⟨c, d⟩ => ?_)
  · exact List.pairwise_map.2 <| (dedup_spec _).1.imp_of_mem fun ha' hb' hne e => hne (hi _ (mem_ids_of_adj ((memL _).1 ha')).2 _
      (mem_ids_of_adj ((memL _).1 hb')).2 e)
  · exact List.Pairwise.sublist (List.filter_sublist) (by simp [around] <;> omega)
  · rcases hpv : pos v with ⟨a, b⟩
    simp only [List.mem_map, memL, List.mem_filter, around, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨u, hadj, hu⟩; have := hin u (mem_ids_of_adj hadj).2; have := (ha v hv u (mem_ids_of_adj hadj).2).1 hadj
      simp only [dist, hpv, hu] at *; omega
    · rintro ⟨hq, hb⟩; obtain ⟨u, hu, hpu⟩ := ho (c, d) hb
      exact ⟨u, (ha v hv u hu).2 (by rw [hpv, hpu]; simp only [dist]; omega), hpu⟩

/-! Breadth-first search gives the steps to every light from a corner and from the next corner.
Part 1: the middle light is `k - 1` steps from both. Part 2: the steps fix every light's place
up to turning and flipping; lights 1, 2, 3 fix that. -/

/-- The lights one step further out than `cur` (and not back in `prev`). -/
def next (G : Graph) (prev cur : List Nat) : List Nat :=
  dedup ((cur.flatMap (nbrs G)).filter fun v => v ∉ prev && v ∉ cur)

/-- The rings `cur`, `next`, … (`n` of them). -/
def rings (G : Graph) : Nat → List Nat → List Nat → List (List Nat)
  | 0, _, _ => []
  | n + 1, prev, cur => cur :: rings G n cur (next G prev cur)

/-- The rings around `c`, enough to reach every light. -/
def ringsFrom (G : Graph) (c : Nat) : List (List Nat) := rings G (2 * (dedup (ids G)).length) [] [c]

theorem toward {G x y k pos} (hP : Placed G x y k pos) {u P s} (hu : u ∈ ids G) (hPs : InSq x y k P)
    (h : dist (pos u) P = s + 1) : ∃ w ∈ ids G, dist (pos w) P = s ∧ Adj G w u := by
  have hu' := hP.1 u hu
  rcases hpu : pos u with ⟨a, b⟩; rcases P with ⟨c, d⟩; rw [hpu] at h hu'
  obtain ⟨q, hq, hqs, hq1⟩ : ∃ q : Int × Int, InSq x y k q ∧ dist q (c, d) = s ∧ dist q (a, b) = 1 := by
    refine if _ : a < c then ⟨(a + 1, b), ?_⟩ else if _ : c < a then ⟨(a - 1, b), ?_⟩
      else if _ : b < d then ⟨(a, b + 1), ?_⟩ else ⟨(a, b - 1), ?_⟩ <;> simp only [dist, InSq] at * <;> omega
  obtain ⟨w, hw, rfl⟩ := hP.2.2.1 q hq; exact ⟨w, hw, hqs, (hP.2.2.2 w hw u hu).2 (hpu ▸ hq1)⟩

theorem rings_spec {G x y k pos} (hP : Placed G x y k pos) {P} (hPs : InSq x y k P) {v} (hv : v ∈ ids G) :
    ∀ n s i prev cur, (∀ u, u ∈ prev ↔ u ∈ ids G ∧ dist (pos u) P + 1 = s) →
      (∀ u, u ∈ cur ↔ u ∈ ids G ∧ dist (pos u) P = s) → dist (pos v) P = s + i → i < n →
      (rings G n prev cur).findIdx (v ∈ ·) = i
  | n + 1, s, i, prev, cur, hp, hc, hd, hi => by
    rw [rings, List.findIdx_cons]; cases i with
    | zero => simp [(hc v).2 ⟨hv, hd⟩]
    | succ i =>
      simp only [show v ∉ cur by grind, decide_false, Bool.false_eq_true, ite_false, Nat.add_right_cancel_iff]
      refine rings_spec hP hPs hv n (s + 1) i cur _ (fun u => by rw [hc, Nat.add_right_cancel_iff]) (fun u => ?_) (by omega) (by omega)
      simp only [next, (dedup_spec _).2, List.mem_filter, List.mem_flatMap, mem_nbrs, Bool.and_eq_true,
        decide_eq_true_eq, hp, hc]
      constructor
      · rintro ⟨⟨w, ⟨hw, hws⟩, ha⟩, h1, h2⟩
        have hu := (mem_ids_of_adj ha).2; have := (hP.2.2.2 w hw u hu).1 ha; simp only [dist] at *; grind
      · rintro ⟨hu, hd⟩
        obtain ⟨w, hw, hws, ha⟩ := toward hP hu hPs (s := s) (by omega); grind

theorem ringsFrom_spec {G x y k pos} (hP : Placed G x y k pos) {c v} (hc : c ∈ ids G) (hv : v ∈ ids G) :
    (ringsFrom G c).findIdx (v ∈ ·) = dist (pos v) (pos c) := by
  -- there are at least `k` lights, so enough rings
  have := (show ((List.range k.toNat).map fun (i : Nat) => (x + (i : Int), y)).Nodup from
    List.pairwise_map.2 (List.nodup_range.imp fun h e => h (by simp only [Prod.mk.injEq, and_true] at e; omega))).length_le_of_subset
    (l₂ := (dedup (ids G)).map pos) fun q hq => by
      simp only [List.mem_map, List.mem_range, (dedup_spec _).2] at hq ⊢; obtain ⟨i, hi, rfl⟩ := hq; exact hP.2.2.1 _ (by omega)
  simp only [List.length_map, List.length_range] at this; have h1 := hP.1 v hv; have h2 := hP.1 c hc
  refine rings_spec hP h2 hv _ 0 _ _ _ (fun u => by simp) (fun u => ?_) (by omega) (by simp only [dist, InSq] at *; omega)
  rw [List.mem_singleton]; exact ⟨fun e => by simp [e, hc, dist], fun ⟨hu, h⟩ => hP.2.1 u hu c hc (by simp [dist] at h; ext <;> omega)⟩

/-- Swap the axes or not, then negate each or not: the 8 ways to turn and flip. -/
def turn (o : Bool × Bool × Bool) (p : Int × Int) : Int × Int :=
  let q := if o.1 then (p.2, p.1) else p
  (if o.2.1 then -q.1 else q.1, if o.2.2 then -q.2 else q.2)

def turns : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)

def add (p q : Int × Int) : Int × Int := (p.1 + q.1, p.2 + q.2)
def sub (p q : Int × Int) : Int × Int := (p.1 - q.1, p.2 - q.2)

theorem turn_sub (o) (p q : Int × Int) : turn o (sub p q) = sub (turn o p) (turn o q) := by
  obtain ⟨a, b, c⟩ := o; cases a <;> cases b <;> cases c <;> simp [turn, sub] <;> omega

/-- A turn is fixed by where it sends two vectors not both on one row, column or diagonal line. -/
theorem turn_eq {o o' : Bool × Bool × Bool} {u w : Int × Int}
    (hs : ¬((turn o u).1 = 0 ∧ (turn o w).1 = 0) ∧ ¬((turn o u).2 = 0 ∧ (turn o w).2 = 0) ∧
      ¬((turn o u).1 = (turn o u).2 ∧ (turn o w).1 = (turn o w).2) ∧ ¬((turn o u).1 = -(turn o u).2 ∧ (turn o w).1 = -(turn o w).2))
    (hu : turn o u = turn o' u) (hw : turn o w = turn o' w) : o = o' := by
  obtain ⟨a, b, c⟩ := o; obtain ⟨a', b', c'⟩ := o'; obtain ⟨u1, u2⟩ := u; obtain ⟨w1, w2⟩ := w
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;> simp [turn, Prod.ext_iff] at * <;> omega

/-- Two turned and shifted copies that agree on three spread points agree everywhere. -/
theorem agree {o o' : Bool × Bool × Bool} {d d' l1 l2 l3 : Int × Int} (l : Int × Int)
    (hs : Spread (add d (turn o l1)) (add d (turn o l2)) (add d (turn o l3))) (h1 : add d (turn o l1) = add d' (turn o' l1))
    (h2 : add d (turn o l2) = add d' (turn o' l2)) (h3 : add d (turn o l3) = add d' (turn o' l3)) :
    add d (turn o l) = add d' (turn o' l) := by
  have e : ∀ i j, add d (turn o i) = add d' (turn o' i) → add d (turn o j) = add d' (turn o' j) →
      turn o (sub j i) = turn o' (sub j i) := fun i j hi hj => by
    rw [turn_sub, turn_sub]; simp only [add, sub, Prod.mk.injEq] at *; omega
  have := turn_eq (u := sub l2 l1) (w := sub l3 l1) (by rw [turn_sub, turn_sub]; simp only [Spread, add, sub] at *; omega)
    (e _ _ h1 h2) (e _ _ h1 h3)
  subst this; simp only [add, Prod.mk.injEq] at *; omega

/-- The corners: lights with two different neighbours. -/
def corners (G : Graph) : List Nat := (dedup (ids G)).filter fun v => (dedup (nbrs G v)).length = 2

abbrev Corner (x y k : Int) (p : Int × Int) : Prop := (p.1 = x ∨ p.1 = x + k - 1) ∧ (p.2 = y ∨ p.2 = y + k - 1)

theorem mem_corners {G x y k pos} (hP : Placed G x y k pos) (hk : 2 ≤ k) (v) :
    v ∈ corners G ↔ v ∈ ids G ∧ Corner x y k (pos v) := by
  simp only [corners, List.mem_filter, decide_eq_true_eq, (dedup_spec _).2]
  refine and_congr_right fun hv => ?_
  have hb := hP.1 v hv; rw [deg_eq hP hv]; rcases hpv : pos v with ⟨a, b⟩; rw [hpv] at hb
  simp only [around, List.filter_cons, List.filter_nil, decide_eq_true_eq, InSq, Corner] at *
  split <;> split <;> split <;> split <;> simp only [List.length_cons, List.length_nil, true_iff] <;> omega

/-- Where `v` is, counting from corner `c` towards the next corner `c2`. -/
def place (D E : Nat → Nat) (c2 v : Nat) : Int × Int :=
  (((D v : Int) - E v + D c2) / 2, ((D v : Int) + E v - D c2) / 2)

/-- A corner next to corner `c`: nearer to `c` than some other corner. -/
def pick2 (G : Graph) (c : Nat) : Nat :=
  let R := ringsFrom G c; let C := corners G
  (C.find? fun v => v ≠ c && C.any fun w => R.findIdx (v ∈ ·) < R.findIdx (w ∈ ·)).getD 0

/-- A turn taking `p 1, p 2, p 3` to `A1, A2, A3` after a shift. -/
def orient (A1 A2 A3 : Int × Int) (p : Nat → Int × Int) : Bool × Bool × Bool :=
  (turns.find? fun o => add (sub A1 (turn o (p 1))) (turn o (p 2)) == A2 &&
    add (sub A1 (turn o (p 1))) (turn o (p 3)) == A3).getD (false, false, false)

def answer2 (G : Graph) (A1 A2 A3 : Int × Int) (t : Nat) : Int × Int :=
  let c := (corners G).headD 0; let c2 := pick2 G c; let R := ringsFrom G c; let R2 := ringsFrom G c2
  let p := place (fun v => R.findIdx (v ∈ ·)) (fun v => R2.findIdx (v ∈ ·)) c2
  let o := orient A1 A2 A3 p; add (sub A1 (turn o (p 1))) (turn o (p t))

theorem place_eq {x y k : Int} {P P2 q : Int × Int} (hk : 2 ≤ k) (hP : Corner x y k P) (hP2 : Corner x y k P2)
    (hd : (dist P2 P : Int) = k - 1) (hq : InSq x y k q) :
    q = add P (turn (decide (P2.1 = P.1), decide (P.1 ≠ x), decide (P.2 ≠ y))
      (((dist q P : Int) - dist q P2 + dist P2 P) / 2, ((dist q P : Int) + dist q P2 - dist P2 P) / 2)) := by
  rcases P with ⟨a, b⟩; rcases P2 with ⟨c, d⟩; rcases q with ⟨e, f⟩
  simp only [Corner, InSq, dist] at *
  generalize hb1 : decide (c = a) = b1; generalize hb2 : decide (a ≠ x) = b2; generalize hb3 : decide (b ≠ y) = b3
  rcases hP with ⟨h1 | h1, h2 | h2⟩ <;> rcases hP2 with ⟨h3 | h3, h4 | h4⟩ <;>
  cases b1 <;> cases b2 <;> cases b3 <;> simp only [decide_eq_true_eq, decide_eq_false_iff_not, ne_eq, Classical.not_not] at hb1 hb2 hb3 <;>
    first | (exfalso; omega) | (simp only [turn, add, ite_true, ite_false, Bool.false_eq_true, Prod.mk.injEq]; omega)

/-- The two corners the search picks: next to each other, `k - 1` apart. -/
theorem frame {G x y k pos} (hP : Placed G x y k pos) (hk : 2 ≤ k) : ∃ c c2, (corners G).headD 0 = c ∧ pick2 G c = c2 ∧
    c ∈ ids G ∧ c2 ∈ ids G ∧ Corner x y k (pos c) ∧ Corner x y k (pos c2) ∧ (dist (pos c2) (pos c) : Int) = k - 1 := by
  have mc := mem_corners hP hk
  -- the first corner `c`
  obtain ⟨c, hc, hcc⟩ : ∃ c, (corners G).headD 0 = c ∧ c ∈ corners G := by
    obtain ⟨u, hu, hpu⟩ := hP.2.2.1 (x, y) (by simp only [InSq]; omega)
    have := (mc u).2 ⟨hu, by rw [hpu]; exact ⟨.inl rfl, .inl rfl⟩⟩; refine ⟨_, rfl, ?_⟩; cases h : corners G <;> simp [h] at this ⊢
  obtain ⟨hci, hcC⟩ := (mc c).1 hcc; have hD := fun v (hv : v ∈ ids G) => ringsFrom_spec hP hci hv
  -- the next corner `c2`: nearer to `c` than some corner `w`
  refine ⟨c, _, hc, rfl, hci, ?_⟩; simp only [pick2]; cases hf : List.find? _ (corners G) with
  | none =>
    rcases hpc : pos c with ⟨px, py⟩; rw [hpc] at hcC
    obtain ⟨u, hu, hpu⟩ := hP.2.2.1 (if px = x then x + k - 1 else x, py) (by simp only [InSq]; split <;> omega)
    obtain ⟨w, hw, hpw⟩ := hP.2.2.1 (if px = x then x + k - 1 else x, if py = y then y + k - 1 else y)
      (by simp only [InSq]; split <;> split <;> omega)
    refine absurd (List.find?_eq_none.1 hf u ((mc u).2 ⟨hu, by rw [hpu]; simp only [Corner]; split <;> omega⟩)) ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, Classical.not_not]
    refine ⟨fun e => ?_, w, (mc w).2 ⟨hw, by rw [hpw]; simp only [Corner]; split <;> split <;> omega⟩, ?_⟩
    · subst e; rw [hpc] at hpu; simp only [Prod.mk.injEq] at hpu; split at hpu <;> omega
    · rw [hD u hu, hD w hw, hpu, hpw, hpc]; simp only [dist]; split <;> split <;> omega
  | some c2 =>
    have := List.find?_some hf; simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at this
    obtain ⟨hne, w, hw, hlt⟩ := this; obtain ⟨hc2i, hc2C⟩ := (mc c2).1 (List.mem_of_find?_eq_some hf)
    obtain ⟨hwi, hwC⟩ := (mc w).1 hw; rw [hD c2 hc2i, hD w hwi] at hlt
    have hne' : pos c2 ≠ pos c := fun e => hne (hP.2.1 _ hc2i _ hci e)
    refine ⟨hc2i, hcC, hc2C, ?_⟩; simp only [dist, Corner, ne_eq, Prod.ext_iff, Option.getD_some] at hne' hlt hcC hc2C hwC ⊢; omega

/-- For odd `k`, the middle of the square is the one point `k - 1` steps from two neighbouring corners. -/
theorem mid_iff {x y k : Int} {P P2 q : Int × Int} (hk : k % 2 = 1) (hP : Corner x y k P) (hP2 : Corner x y k P2)
    (hd : (dist P2 P : Int) = k - 1) (hq : InSq x y k q) :
    dist q P = dist P2 P ∧ dist q P2 = dist P2 P ↔ q = (x + k / 2, y + k / 2) := by
  rcases P with ⟨a, b⟩; rcases P2 with ⟨c, d⟩; rcases q with ⟨e, f⟩
  simp only [Corner, InSq, dist, Prod.mk.injEq] at *
  rcases hP with ⟨h1 | h1, h2 | h2⟩ <;> rcases hP2 with ⟨h3 | h3, h4 | h4⟩ <;> omega

/-- Part 1: the light `k - 1` steps from both picked corners (else the first light: then there is only one). -/
def mid (G : Graph) : Nat :=
  let c := (corners G).headD 0; let c2 := pick2 G c; let R := ringsFrom G c; let R2 := ringsFrom G c2
  ((ids G).find? fun v => R.findIdx (v ∈ ·) = R.findIdx (c2 ∈ ·) && R2.findIdx (v ∈ ·) = R.findIdx (c2 ∈ ·)).getD ((ids G).headD 0)

/-- The middle light, with the proof that it is the only one (if the manual describes a grid at all). -/
def solve1 (G : Graph) : {m // ∀ m', IsMiddle G m' → m' = m} :=
  ⟨mid G, fun m ⟨hm, x, y, k, pos, hP, hk, hpos⟩ => by
    have hb := hP.1 m hm
    by_cases hk2 : k < 2
    · have hin : mid G ∈ ids G := by
        dsimp only [mid]; cases h : List.find? _ (ids G)
        · cases h : ids G with | nil => simp [h] at hm | cons a _ => simp
        · exact List.mem_of_find?_eq_some h
      have := hP.1 _ hin; exact hP.2.1 _ hm _ hin (by simp only [InSq] at *; ext <;> omega)
    obtain ⟨c, c2, hc, hpick, hci, hc2i, hcC, hc2C, hd2⟩ := frame hP (by omega)
    have key : ∀ v ∈ ids G, ((ringsFrom G c).findIdx (v ∈ ·) = (ringsFrom G c).findIdx (c2 ∈ ·) ∧
        (ringsFrom G c2).findIdx (v ∈ ·) = (ringsFrom G c).findIdx (c2 ∈ ·) ↔ pos v = (x + k / 2, y + k / 2)) := fun v hv => by
      rw [ringsFrom_spec hP hci hv, ringsFrom_spec hP hc2i hv, ringsFrom_spec hP hci hc2i]; exact mid_iff hk hcC hc2C hd2 (hP.1 v hv)
    subst hc hpick; dsimp only [mid]; cases hv : List.find? _ (ids G)
    · exact absurd ((key m hm).2 hpos) (by simpa using List.find?_eq_none.1 hv m hm)
    · have := List.find?_some hv; simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      exact hP.2.1 _ hm _ (List.mem_of_find?_eq_some hv) (hpos.trans ((key _ (List.mem_of_find?_eq_some hv)).1 this).symm)⟩

theorem answer2_eq {G A1 A2 A3 t a} (hs : Spread A1 A2 A3) (h : IsAt G A1 A2 A3 t a) : a = answer2 G A1 A2 A3 t := by
  obtain ⟨ht, h1, h2, h3, x, y, k, pos, hP, e1, e2, e3, rfl⟩ := h
  have hk : 2 ≤ k := Int.not_lt.1 fun hk => absurd (hP.2.1 1 h1 2 h2 (by
    have := hP.1 1 h1; have := hP.1 2 h2; simp only [InSq] at *; ext <;> omega)) (by decide)
  obtain ⟨c, c2, hc, hpick, hci, hc2i, hcC, hc2C, hd2⟩ := frame hP hk
  -- every light sits where `place` says, turned and shifted
  simp only [answer2, hc, hpick]
  generalize hp : place (fun v => (ringsFrom G c).findIdx (v ∈ ·)) (fun v => (ringsFrom G c2).findIdx (v ∈ ·)) c2 = p
  let u := (decide ((pos c2).1 = (pos c).1), decide ((pos c).1 ≠ x), decide ((pos c).2 ≠ y))
  have hp : ∀ v ∈ ids G, pos v = add (pos c) (turn u (p v)) := fun v hv => by
    rw [← hp]; simp only [place, ringsFrom_spec hP hci hv, ringsFrom_spec hP hc2i hv, ringsFrom_spec hP hci hc2i]
    exact place_eq hk hcC hc2C hd2 (hP.1 v hv)
  have h1' : sub A1 (turn u (p 1)) = pos c := by rw [← e1, hp 1 h1]; simp [add, sub]
  -- the search finds a turn, and every fitting turn gives the same answer
  unfold orient; cases hf : List.find? _ turns
  · refine absurd (List.find?_eq_none.1 hf u ?_) (by simp [h1', ← hp 2 h2, ← hp 3 h3, e2, e3])
    obtain ⟨a, b, c⟩ := u; cases a <;> cases b <;> cases c <;> decide
  have hok := List.find?_some hf; simp only [Bool.and_eq_true, beq_iff_eq] at hok; rw [Option.getD_some, hp t ht]
  refine agree (l1 := p 1) (l2 := p 2) (l3 := p 3) _ (by rw [← hp 1 h1, ← hp 2 h2, ← hp 3 h3, e1, e2, e3]; exact hs)
    (by rw [← hp 1 h1, e1]; simp [add, sub]) (by rw [← hp 2 h2, e2, hok.1]) (by rw [← hp 3 h3, e3, hok.2])

/-- Where light `t` goes, with the proof that it is the only possible place (if the manual describes a grid). -/
def solve2 (G : Graph) (A1 A2 A3 : Int × Int) (hs : Spread A1 A2 A3) (t : Nat) :
    {a // ∀ a', IsAt G A1 A2 A3 t a' → a' = a} :=
  ⟨answer2 G A1 A2 A3 t, fun _ h => answer2_eq hs h⟩

def ex := parse "7-8\n6-9,8\n1-4,6\n5-7,6,2\n9-2,4\n3-1\n8-3"
#guard (solve1 ex).val == 6
#guard (solve2 ex (11, 20) (10, 22) (12, 20) (by decide) 7).val == (12, 22)

def main : IO Unit := do
  let G := parse (← IO.FS.readFile "day6/6.txt")
  let (a, b) := (solve2 G (47, 30) (29, 59) (56, 35) (by decide) 2026).val
  IO.println s!"{(solve1 G).val} {a},{b}"
