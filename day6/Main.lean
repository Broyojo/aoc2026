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
  simp only [nbrs, Adj, List.mem_flatMap, List.mem_append]
  constructor <;> rintro ⟨e, he, h⟩ <;> refine ⟨e, he, ?_⟩ <;> grind

theorem mem_ids_of_adj {G u v} (h : Adj G u v) : u ∈ ids G ∧ v ∈ ids G := by
  obtain ⟨e, he, h⟩ := h; simp only [ids, List.mem_flatMap, List.mem_cons]; grind

/-- How many different lights of `S` are wired to `v`. -/
def deg (G : Graph) (S : List Nat) (v : Nat) : Nat := (dedup ((nbrs G v).filter (· ∈ S))).length

def around (p : Int × Int) : List (Int × Int) := [(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)]

theorem deg_eq {G x y k pos S x' y' k' v} (hP : Placed G x y k pos)
    (hR : x ≤ x' ∧ y ≤ y' ∧ x' + k' ≤ x + k ∧ y' + k' ≤ y + k)
    (hS : ∀ u, u ∈ S ↔ u ∈ ids G ∧ InSq x' y' k' (pos u)) (hv : v ∈ ids G) :
    deg G S v = ((around (pos v)).filter fun q => decide (InSq x' y' k' q)).length := by
  obtain ⟨-, hi, ho, ha⟩ := hP
  have memL : ∀ u, u ∈ dedup ((nbrs G v).filter (· ∈ S)) ↔ Adj G v u ∧ u ∈ S := by
    simp [(dedup_spec _).2, mem_nbrs]
  rw [deg, ← List.length_map (f := pos)]
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ?_ ?_).2 fun ⟨c, d⟩ => ?_)
  · exact List.pairwise_map.2 <| (dedup_spec _).1.imp_of_mem fun {a b} ha' hb' (hne : a ≠ b) (e : pos a = pos b) =>
      hne (hi _ (mem_ids_of_adj ((memL _).1 ha').1).2 _ (mem_ids_of_adj ((memL _).1 hb').1).2 e)
  · exact List.Pairwise.sublist (List.filter_sublist) (by simp [around] <;> omega)
  · rcases hpv : pos v with ⟨a, b⟩
    simp only [List.mem_map, memL, List.mem_filter, around, decide_eq_true_eq, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨u, ⟨hadj, huS⟩, hu⟩
      have hd := (ha v hv u (mem_ids_of_adj hadj).2).1 hadj
      have hb := ((hS u).1 huS).2
      rw [hpv, hu] at hd; rw [hu] at hb; simp only [dist] at hd; exact ⟨by omega, hb⟩
    · rintro ⟨hq, hb⟩
      obtain ⟨u, hu, hpu⟩ := ho (c, d) (by simp only [InSq] at *; omega)
      exact ⟨u, ⟨(ha v hv u hu).2 (by rw [hpv, hpu]; simp only [dist]; omega), (hS u).2 ⟨hu, hpu ▸ hb⟩⟩, hpu⟩

/-! Part 1: peel off the lights with fewer than 4 neighbours left until one light is left. -/

def keep (G : Graph) (S : List Nat) (v : Nat) : Bool := 4 ≤ deg G S v

def peel (G : Graph) (S : List Nat) : Option Nat :=
  if S.filter (keep G S) = [] then S.head?
  else if _ : (S.filter (keep G S)).length < S.length then peel G (S.filter (keep G S)) else none
termination_by S.length
decreasing_by simpa using List.length_filter_lt_length_iff_exists.1 ‹_›

/-- After `t` peels exactly the lights at least `t` steps from the edge are left. -/
theorem peel_correct {G x y k pos} (hP : Placed G x y k pos) (hk : k % 2 = 1) :
    ∀ n : Nat, ∀ t S, k / 2 - t = n → 0 ≤ t → (∀ u, u ∈ S ↔ u ∈ ids G ∧ InSq (x + t) (y + t) (k - 2 * t) (pos u)) →
      ∃ m, peel G S = some m ∧ m ∈ ids G ∧ pos m = (x + k / 2, y + k / 2) := by
  intro n; induction n with
  | zero => ?_ | succ n ih => ?_ <;> intro t S hn ht hS <;>
    have keep_iff : ∀ v ∈ S, keep G S v ↔ InSq (x + t + 1) (y + t + 1) (k - 2 * t - 2) (pos v) := fun v hv => by
      have := (hS v).1 hv
      rw [keep, decide_eq_true_eq, deg_eq hP (by omega) hS this.1]; rcases hpv : pos v with ⟨a, b⟩; rw [hpv] at this
      simp only [around, List.filter_cons, List.filter_nil, decide_eq_true_eq, InSq] at *
      split <;> split <;> split <;> split <;> simp only [List.length_cons, List.length_nil] <;> omega
  all_goals obtain ⟨c, hc, hfc⟩ := hP.2.2.1 (x + k / 2, y + k / 2) (by simp only [InSq]; omega)
  all_goals have hcS : c ∈ S := (hS c).2 ⟨hc, by simp only [hfc, InSq]; omega⟩
  · have : S.filter (keep G S) = [] := List.eq_nil_iff_forall_not_mem.2 fun u hu => by
      obtain ⟨h, hk'⟩ := List.mem_filter.1 hu; have := (keep_iff u h).1 hk'; omega
    rw [peel.eq_1]; simp only [this, ite_true]
    cases S with
    | nil => cases hcS
    | cons h _ =>
      obtain ⟨hh, h1, h2, h3, h4⟩ := (hS h).1 (by simp)
      exact ⟨h, rfl, hh, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩
  · have hS' : ∀ u, u ∈ S.filter (keep G S) ↔ u ∈ ids G ∧ InSq (x + (t + 1)) (y + (t + 1)) (k - 2 * (t + 1)) (pos u) :=
      fun u => by
        rw [List.mem_filter]; constructor
        · rintro ⟨h, hk'⟩; have := (keep_iff u h).1 hk'; exact ⟨((hS u).1 h).1, by omega⟩
        · rintro ⟨h, hb⟩
          have hu : u ∈ S := (hS u).2 ⟨h, by omega⟩
          exact ⟨hu, (keep_iff u hu).2 (by omega)⟩
    have hne : S.filter (keep G S) ≠ [] := List.ne_nil_of_mem ((hS' c).2 ⟨hc, by simp only [hfc, InSq]; omega⟩)
    obtain ⟨d, hd, hfd⟩ := hP.2.2.1 (x + t, y + t) (by simp only [InSq]; omega)
    have hdS : d ∈ S := (hS d).2 ⟨hd, by simp only [hfd, InSq]; omega⟩
    have hlt : (S.filter (keep G S)).length < S.length := List.length_filter_lt_length_iff_exists.2
      ⟨d, hdS, fun h => by have := (keep_iff d hdS).1 h; simp only [hfd, InSq] at this; omega⟩
    rw [peel.eq_1]; simp only [hne, hlt, ite_false, dite_true]
    exact ih (t + 1) _ (by omega) (by omega) hS'

theorem mem_dedup_ids {G x y k pos} (hP : Placed G x y k pos) (u) :
    u ∈ dedup (ids G) ↔ u ∈ ids G ∧ InSq x y k (pos u) := by
  rw [(dedup_spec _).2]; exact ⟨fun hu => ⟨hu, hP.1 u hu⟩, And.left⟩

/-- The middle light, with the proof that it is the only one (if the manual describes a grid at all). -/
def solve1 (G : Graph) : {m // ∀ m', IsMiddle G m' → m' = m} :=
  ⟨(peel G (dedup (ids G))).getD 0, fun _ ⟨hm, x, y, k, pos, hP, hk, hpos⟩ => by
    obtain ⟨m, he, hmi, hpm⟩ := peel_correct hP hk (k / 2).toNat 0 _
      (by have := hP.1 _ hm; simp only [InSq] at this; omega) (Int.le_refl _)
      fun u => by simpa using mem_dedup_ids hP u
    rw [he]; exact hP.2.1 _ hm _ hmi (hpos.trans hpm.symm)⟩

/-! Part 2: breadth-first search gives the steps to every light from a corner and from the next corner,
which fixes every light's place up to turning and flipping; lights 1, 2, 3 fix that. -/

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
  have : ∃ q : Int × Int, InSq x y k q ∧ dist q (c, d) = s ∧ dist q (a, b) = 1 := by
    refine if _ : a < c then ⟨(a + 1, b), ?_⟩ else if _ : c < a then ⟨(a - 1, b), ?_⟩
      else if _ : b < d then ⟨(a, b + 1), ?_⟩ else ⟨(a, b - 1), ?_⟩ <;> simp only [dist, InSq] at * <;> omega
  obtain ⟨q, hq, hqs, hq1⟩ := this
  obtain ⟨w, hw, rfl⟩ := hP.2.2.1 q hq
  exact ⟨w, hw, hqs, (hP.2.2.2 w hw u hu).2 (hpu ▸ hq1)⟩

theorem rings_spec {G x y k pos} (hP : Placed G x y k pos) {P} (hPs : InSq x y k P) {v} (hv : v ∈ ids G) :
    ∀ n s i prev cur, (∀ u, u ∈ prev ↔ u ∈ ids G ∧ dist (pos u) P + 1 = s) →
      (∀ u, u ∈ cur ↔ u ∈ ids G ∧ dist (pos u) P = s) → dist (pos v) P = s + i → i < n →
      (rings G n prev cur).findIdx (v ∈ ·) = i
  | n + 1, s, i, prev, cur, hp, hc, hd, hi => by
    rw [rings, List.findIdx_cons]
    cases i with
    | zero => simp [(hc v).2 ⟨hv, hd⟩]
    | succ i =>
      have : v ∉ cur := fun h => by have := ((hc v).1 h).2; omega
      simp only [this, decide_false, Bool.false_eq_true, ite_false, Nat.add_right_cancel_iff]
      refine rings_spec hP hPs hv n (s + 1) i cur _ (fun u => by rw [hc, Nat.add_right_cancel_iff]) (fun u => ?_) (by omega) (by omega)
      simp only [next, (dedup_spec _).2, List.mem_filter, List.mem_flatMap, mem_nbrs, Bool.and_eq_true,
        decide_eq_true_eq, hp, hc]
      constructor
      · rintro ⟨⟨w, ⟨hw, hws⟩, ha⟩, h1, h2⟩
        have hu := (mem_ids_of_adj ha).2
        have h1 : dist (pos u) P + 1 ≠ s := fun e => h1 ⟨hu, e⟩
        have h2 : dist (pos u) P ≠ s := fun e => h2 ⟨hu, e⟩
        have := (hP.2.2.2 w hw u hu).1 ha
        simp only [dist] at *; exact ⟨hu, by omega⟩
      · rintro ⟨hu, hd⟩
        obtain ⟨w, hw, hws, ha⟩ := toward hP hu hPs (s := s) (by omega)
        exact ⟨⟨w, ⟨hw, hws⟩, ha⟩, fun ⟨_, e⟩ => by omega, fun ⟨_, e⟩ => by omega⟩

theorem side_le {G x y k pos} (hP : Placed G x y k pos) : k ≤ (dedup (ids G)).length := by
  have := (show ((List.range k.toNat).map fun (i : Nat) => (x + (i : Int), y)).Nodup from
    List.pairwise_map.2 (List.nodup_range.imp fun h e => h (by simp only [Prod.mk.injEq, and_true] at e; omega))).length_le_of_subset
    (l₂ := (dedup (ids G)).map pos) fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq; simp only [List.mem_range] at hi
      obtain ⟨v, hv, hpv⟩ := hP.2.2.1 (x + i, y) (by simp only [InSq]; omega)
      exact List.mem_map.2 ⟨v, ((dedup_spec _).2 v).2 hv, hpv⟩
  simp only [List.length_map, List.length_range] at this; omega

theorem ringsFrom_spec {G x y k pos} (hP : Placed G x y k pos) {c v} (hc : c ∈ ids G) (hv : v ∈ ids G) :
    (ringsFrom G c).findIdx (v ∈ ·) = dist (pos v) (pos c) := by
  have := side_le hP; have h1 := hP.1 v hv; have h2 := hP.1 c hc
  refine rings_spec hP h2 hv _ 0 _ _ _ (fun u => by simp) (fun u => ?_) (by omega) (by simp only [dist, InSq] at *; omega)
  simp only [List.mem_singleton]
  exact ⟨fun e => by subst e; exact ⟨hc, by simp [dist]⟩, fun ⟨hu, h⟩ => hP.2.1 u hu c hc (Prod.ext (by simp only [dist] at h; omega)
    (by simp only [dist] at h; omega))⟩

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
  cases a <;> cases b <;> cases c <;> cases a' <;> cases b' <;> cases c' <;>
    simp only [turn, Prod.mk.injEq, ite_true, ite_false, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false,
      true_and] at * <;> omega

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

/-- The corners: lights with two neighbours. -/
def corners (G : Graph) : List Nat := let S := dedup (ids G); S.filter fun v => deg G S v = 2

abbrev Corner (x y k : Int) (p : Int × Int) : Prop := (p.1 = x ∨ p.1 = x + k - 1) ∧ (p.2 = y ∨ p.2 = y + k - 1)

theorem mem_corners {G x y k pos} (hP : Placed G x y k pos) (hk : 2 ≤ k) (v) :
    v ∈ corners G ↔ v ∈ ids G ∧ Corner x y k (pos v) := by
  simp only [corners, List.mem_filter, decide_eq_true_eq, mem_dedup_ids hP]
  constructor
  · rintro ⟨⟨hv, hb⟩, hd⟩; refine ⟨hv, ?_⟩
    rw [deg_eq hP (by omega) (mem_dedup_ids hP) hv] at hd; rcases hpv : pos v with ⟨a, b⟩; rw [hpv] at hb hd
    simp only [around, List.filter_cons, List.filter_nil, decide_eq_true_eq, InSq] at *
    split at hd <;> split at hd <;> split at hd <;> split at hd <;> simp only [List.length_cons, List.length_nil] at hd <;>
      omega
  · rintro ⟨hv, hc⟩; refine ⟨⟨hv, hP.1 v hv⟩, ?_⟩
    have hb := hP.1 v hv
    rw [deg_eq hP (by omega) (mem_dedup_ids hP) hv]; rcases hpv : pos v with ⟨a, b⟩; rw [hpv] at hb hc
    simp only [around, List.filter_cons, List.filter_nil, decide_eq_true_eq, InSq] at *
    split <;> split <;> split <;> split <;> simp only [List.length_cons, List.length_nil] <;> omega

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

theorem orient_spec {A1 A2 A3 p} (h : ∃ o, add (sub A1 (turn o (p 1))) (turn o (p 2)) = A2 ∧
    add (sub A1 (turn o (p 1))) (turn o (p 3)) = A3) : add (sub A1 (turn (orient A1 A2 A3 p) (p 1))) (turn (orient A1 A2 A3 p) (p 2)) = A2 ∧
    add (sub A1 (turn (orient A1 A2 A3 p) (p 1))) (turn (orient A1 A2 A3 p) (p 3)) = A3 := by
  obtain ⟨o, h⟩ := h
  obtain ⟨o', ho⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨o, by obtain ⟨a, b, c⟩ := o; cases a <;> cases b <;>
    cases c <;> decide, by simp [h]⟩ : (turns.find? fun o => add (sub A1 (turn o (p 1))) (turn o (p 2)) == A2 &&
      add (sub A1 (turn o (p 1))) (turn o (p 3)) == A3).isSome)
  have := List.find?_some ho; simp only [Bool.and_eq_true, beq_iff_eq] at this
  simp only [orient, ho, Option.getD_some]; exact this

def answer2 (G : Graph) (A1 A2 A3 : Int × Int) (t : Nat) : Int × Int :=
  let c := (corners G).headD 0
  let c2 := pick2 G c
  let R := ringsFrom G c
  let R2 := ringsFrom G c2
  let p := place (fun v => R.findIdx (v ∈ ·)) (fun v => R2.findIdx (v ∈ ·)) c2
  let o := orient A1 A2 A3 p
  add (sub A1 (turn o (p 1))) (turn o (p t))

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

theorem answer2_eq {G A1 A2 A3 t a} (hs : Spread A1 A2 A3) (h : IsAt G A1 A2 A3 t a) : a = answer2 G A1 A2 A3 t := by
  obtain ⟨ht, h1, h2, h3, x, y, k, pos, hP, e1, e2, e3, rfl⟩ := h
  have hk : 2 ≤ k := Int.not_lt.1 fun hk => absurd (hP.2.1 1 h1 2 h2 (by
    have := hP.1 1 h1; have := hP.1 2 h2; simp only [InSq] at *; exact Prod.ext (by omega) (by omega))) (by decide)
  have mc := mem_corners hP hk
  have light : ∀ p, InSq x y k p → ∃ v ∈ ids G, pos v = p := hP.2.2.1
  -- the first corner `c`
  obtain ⟨c, hc, hcc⟩ : ∃ c, (corners G).headD 0 = c ∧ c ∈ corners G := by
    obtain ⟨u, hu, hpu⟩ := light (x, y) (by simp only [InSq]; omega)
    cases h : corners G with
    | nil => exact absurd ((mc u).2 ⟨hu, by rw [hpu]; exact ⟨.inl rfl, .inl rfl⟩⟩) (by simp [h])
    | cons c _ => exact ⟨c, rfl, by simp⟩
  obtain ⟨hci, hcC⟩ := (mc c).1 hcc
  have hD := fun v (hv : v ∈ ids G) => ringsFrom_spec hP hci hv
  -- the next corner `c2`
  obtain ⟨c2, hc2m, hne, ⟨w, hw, hlt⟩, hpick⟩ : ∃ c2 ∈ corners G, c2 ≠ c ∧ (∃ w ∈ corners G,
      (ringsFrom G c).findIdx (c2 ∈ ·) < (ringsFrom G c).findIdx (w ∈ ·)) ∧ pick2 G c = c2 := by
    rcases hpc : pos c with ⟨px, py⟩; rw [hpc] at hcC
    obtain ⟨u, hu, hpu⟩ := light (if px = x then x + k - 1 else x, py) (by simp only [InSq]; split <;> omega)
    obtain ⟨w, hw, hpw⟩ := light (if px = x then x + k - 1 else x, if py = y then y + k - 1 else y)
      (by simp only [InSq]; split <;> split <;> omega)
    have hum : u ∈ corners G := (mc u).2 ⟨hu, by rw [hpu]; simp only [Corner]; split <;> omega⟩
    have hwm : w ∈ corners G := (mc w).2 ⟨hw, by rw [hpw]; simp only [Corner]; split <;> split <;> omega⟩
    obtain ⟨c2, hf⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨u, hum, by
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
      refine ⟨fun e => ?_, w, hwm, ?_⟩
      · subst e; rw [hpc] at hpu; simp only [Prod.mk.injEq] at hpu; split at hpu <;> omega
      · rw [hD u hu, hD w hw, hpu, hpw, hpc]; simp only [dist]; split <;> split <;> omega⟩ :
      ((corners G).find? fun v => v ≠ c && (corners G).any fun w =>
        (ringsFrom G c).findIdx (v ∈ ·) < (ringsFrom G c).findIdx (w ∈ ·)).isSome)
    have := List.find?_some hf
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at this
    obtain ⟨hne, w, hw, hlt⟩ := this
    exact ⟨c2, List.mem_of_find?_eq_some hf, hne, ⟨w, hw, hlt⟩, by simp only [pick2, hf, Option.getD_some]⟩
  obtain ⟨hc2i, hc2C⟩ := (mc c2).1 hc2m
  have hd2 : (dist (pos c2) (pos c) : Int) = k - 1 := by
    obtain ⟨hwi, hwC⟩ := (mc w).1 hw
    rw [hD c2 hc2i, hD w hwi] at hlt
    have hne' : pos c2 ≠ pos c := fun e => hne (hP.2.1 _ hc2i _ hci e)
    generalize pos c2 = P2 at *; generalize pos c = P at *; generalize pos w = W at *
    rcases P2 with ⟨a, b⟩; rcases P with ⟨a', b'⟩; rcases W with ⟨a'', b''⟩
    simp only [dist, Corner, ne_eq, Prod.mk.injEq] at hne' hlt hcC hc2C hwC ⊢
    rcases hcC with ⟨rfl | rfl, rfl | rfl⟩ <;> rcases hc2C with ⟨rfl | rfl, rfl | rfl⟩ <;> omega
  have hE := fun v (hv : v ∈ ids G) => ringsFrom_spec hP hc2i hv
  -- every light sits where `place` says, turned and shifted
  show pos t = add (sub A1 (turn (orient A1 A2 A3 _) _)) (turn (orient A1 A2 A3 _) _)
  rw [hc, hpick]
  generalize hp : place (fun v => (ringsFrom G c).findIdx (v ∈ ·)) (fun v => (ringsFrom G c2).findIdx (v ∈ ·)) c2 = p
  let u := (decide ((pos c2).1 = (pos c).1), decide ((pos c).1 ≠ x), decide ((pos c).2 ≠ y))
  have hp : ∀ v ∈ ids G, pos v = add (pos c) (turn u (p v)) := fun v hv => by
    rw [← hp]; simp only [place, hD v hv, hE v hv, hD c2 hc2i]
    exact place_eq hk hcC hc2C hd2 (hP.1 v hv)
  have h1' : sub A1 (turn u (p 1)) = pos c := by rw [← e1, hp 1 h1]; simp [add, sub]
  -- the search finds a turn, and every fitting turn gives the same answer
  have hok := orient_spec (A1 := A1) (A2 := A2) (A3 := A3) (p := p) ⟨u, by rw [h1', ← hp 2 h2, e2], by rw [h1', ← hp 3 h3, e3]⟩
  generalize orient A1 A2 A3 p = o at hok ⊢
  rw [hp t ht]
  refine agree (l1 := p 1) (l2 := p 2) (l3 := p 3) _ (by rw [← hp 1 h1, ← hp 2 h2, ← hp 3 h3, e1, e2, e3]; exact hs) ?_ ?_ ?_
  · rw [← hp 1 h1, e1]; simp [add, sub]
  · rw [← hp 2 h2, e2, hok.1]
  · rw [← hp 3 h3, e3, hok.2]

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
