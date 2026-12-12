import Std.Data.HashMap
open Std

/-! # Day 12: Unfathomable Workshop
Spec: `parse`, `opn` (which cells of a block are empty), `Walk`, `Fewest`, and the type of `solve`. -/

structure Room where
  tmpl : Array (Array Char)
  plan : Array (Array Char)

/-- Each room: its name, then its recursive template, then its mundane plan (two equal halves). -/
def parse (s : String) : HashMap Char Room :=
  HashMap.ofList (((s.splitOn "Room \"").drop 1).map fun b =>
    let ls := (((b.splitOn "\n").drop 1).map (·.trimAscii.toString.toList.toArray)).filter (·.size > 0)
    (b.toList.headD ' ', ⟨(ls.take (ls.length / 2)).toArray, (ls.drop (ls.length / 2)).toArray⟩))

def at' (rows : Array (Array Char)) (r c : Nat) (d : Char) : Char := ((rows[r]?).bind (·[c]?)).getD d

section
variable (rs : HashMap Char Room) (n : Nat)

def tmplAt (X : Char) (i j : Nat) : Char := ((rs[X]?).map fun R => at' R.tmpl i j ' ').getD ' '
def planAt (X : Char) (r c : Nat) : Char := ((rs[X]?).map fun R => at' R.plan r c '#').getD '#'

/-- Is cell `(r, c)` of a level-`k` block of room `X` empty? Level 0 is `X` in mundane mode (`n × n`);
level `k + 1` is `X` in recursive mode: its `n × n` template of letters, each a level-`k` block. -/
def opn : Nat → Char → Nat → Nat → Bool
  | 0, X, r, c => planAt rs X r c == '.'
  | k + 1, X, r, c => opn k (tmplAt rs X (r / n ^ (k + 1)) (c / n ^ (k + 1))) (r % n ^ (k + 1)) (c % n ^ (k + 1))

/-- An empty cell inside the level-`k` block of `X`, which is `n ^ (k + 1)` cells wide. -/
def ok (k : Nat) (X : Char) (v : Nat × Nat) : Bool := v.1 < n ^ (k + 1) && v.2 < n ^ (k + 1) && opn rs n k X v.1 v.2
end

def Adj (a b : Nat × Nat) : Prop :=
  a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∨ a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1)

/-- `Walk ok a b m`: `m` steps up, down, left or right from `a` to `b`, all on cells where `ok`. -/
inductive Walk (ok : Nat × Nat → Bool) : Nat × Nat → Nat × Nat → Nat → Prop
  | nil (a) : Walk ok a a 0
  | step {a b c m} : Walk ok a b m → ok b → ok c → Adj b c → Walk ok a c (m + 1)

/-- `m` is the fewest steps from an empty cell in the leftmost column to one in the rightmost. -/
def Fewest (ok : Nat × Nat → Bool) (L m : Nat) : Prop :=
  (∃ s t, s.2 = 0 ∧ t.2 + 1 = L ∧ ok s ∧ ok t ∧ Walk ok s t m) ∧
  ∀ s t m', s.2 = 0 → t.2 + 1 = L → ok s → ok t → Walk ok s t m' → m ≤ m'

theorem Fewest.unique {ok L m m'} (h : Fewest ok L m) (h' : Fewest ok L m') : m = m' := by
  obtain ⟨⟨s, t, h1, h2, h3, h4, h5⟩, h6⟩ := h; obtain ⟨⟨s', t', h1', h2', h3', h4', h5'⟩, h6'⟩ := h'
  exact Nat.le_antisymm (h6 _ _ _ h1' h2' h3' h4' h5') (h6' _ _ _ h1 h2 h3 h4 h5)

/-- The size of the templates, taken from room `T`. -/
def size (rs : HashMap Char Room) : Nat := ((rs['T']?).map (·.tmpl.size)).getD 0

/-! ## Walks and distance labels -/

theorem Walk.trans {ok a b c m m'} (h : Walk ok a b m) : Walk ok b c m' → Walk ok a c (m + m')
  | .nil _ => h
  | .step w hb hc hbc => .step (h.trans w) hb hc hbc

theorem Walk.map {ok ok' : Nat × Nat → Bool} (f : Nat × Nat → Nat × Nat) (hf : ∀ v, ok v → ok' (f v))
    (ha : ∀ a b, Adj a b → Adj (f a) (f b)) {a b m} : Walk ok a b m → Walk ok' (f a) (f b) m
  | .nil _ => .nil _
  | .step w hb hc hbc => .step (w.map f hf ha) (hf _ hb) (hf _ hc) (ha _ _ hbc)

theorem Walk.ok_end {ok a b m} (ha : ok a) : Walk ok a b m → ok b
  | .nil _ => ha
  | .step _ _ hc _ => hc

theorem Adj.symm {a b} (h : Adj a b) : Adj b a := by unfold Adj at *; omega

/-- A distance label that grows by at most one per step (`none` means unreachable). -/
def Lip (ok : Nat × Nat → Bool) (φ : Nat × Nat → Option Nat) : Prop :=
  ∀ u v x, ok u → ok v → Adj u v → φ u = some x → ∃ y, φ v = some y ∧ y ≤ x + 1

theorem Lip.walk {ok φ} (h : Lip ok φ) {a b m} (w : Walk ok a b m) {x} (hx : φ a = some x) :
    ∃ y, φ b = some y ∧ y ≤ x + m := by
  induction w with
  | nil => exact ⟨x, hx, by omega⟩
  | step _ hb hc hbc ih =>
    obtain ⟨y, hy, hle⟩ := ih; obtain ⟨z, hz, hle'⟩ := h _ _ _ hb hc hbc hy; exact ⟨z, hz, by omega⟩

def omin : Option Nat → Option Nat → Option Nat
  | some a, some b => some (min a b)
  | a, none => a
  | none, b => b

def ominL : List (Option Nat) → Option Nat
  | [] => none
  | a :: l => omin a (ominL l)

theorem ominL_mem : ∀ {l : List (Option Nat)} {c}, ominL l = some c → some c ∈ l
  | [], _, h => by simp [ominL] at h
  | a :: l, c, h => by
    have ih : ∀ {c}, ominL l = some c → some c ∈ l := ominL_mem
    simp only [ominL] at h
    cases a <;> cases hl : ominL l <;> simp only [hl, omin, Option.some.injEq, reduceCtorEq] at h
    · exact List.mem_cons_of_mem _ (ih (hl.trans (congrArg some h)))
    · exact List.mem_cons.2 (.inl (congrArg some h.symm))
    · rename_i x b
      by_cases hx : x ≤ b
      · exact List.mem_cons.2 (.inl (by rw [← h, Nat.min_eq_left hx]))
      · exact List.mem_cons_of_mem _ (ih (by rw [hl, ← h, Nat.min_eq_right (by omega)]))

theorem ominL_le : ∀ {l : List (Option Nat)} {a}, some a ∈ l → ∃ c, ominL l = some c ∧ c ≤ a
  | [], _, h => by simp at h
  | b :: l, a, h => by
    have ih : ∀ {a}, some a ∈ l → ∃ c, ominL l = some c ∧ c ≤ a := ominL_le
    simp only [ominL]
    rcases List.mem_cons.1 h with rfl | h
    · cases hl : ominL l with
      | none => exact ⟨a, rfl, Nat.le_refl _⟩
      | some c => exact ⟨min a c, rfl, Nat.min_le_left _ _⟩
    · obtain ⟨c, hc, hle⟩ := ih h; rw [hc]
      cases b with
      | none => exact ⟨c, rfl, hle⟩
      | some x => exact ⟨min x c, rfl, by omega⟩

def oadd (a b : Option Nat) : Option Nat := a.bind fun x => b.map (x + ·)

theorem oadd_eq {a b c} : oadd a b = some c ↔ ∃ x y, a = some x ∧ b = some y ∧ c = x + y := by
  cases a <;> cases b <;> simp [oadd] <;> omega

/-- `a ≤ b`, where `none` is infinite. -/
def ole : Option Nat → Option Nat → Bool
  | _, none => true
  | some x, some y => x ≤ y
  | none, some _ => false

theorem ole_some {a x} (h : ole a (some x) = true) : ∃ y, a = some y ∧ y ≤ x := by
  cases a <;> simp_all [ole]

/-! ## Breadth-first search with a proof -/

def nbrs (u : Nat × Nat) : List (Nat × Nat) :=
  [(u.1 + 1, u.2), (u.1, u.2 + 1)] ++ (if 0 < u.1 then [(u.1 - 1, u.2)] else []) ++
    (if 0 < u.2 then [(u.1, u.2 - 1)] else [])

theorem mem_nbrs {u v : Nat × Nat} : v ∈ nbrs u ↔ Adj u v := by
  obtain ⟨a, b⟩ := u; obtain ⟨c, d⟩ := v
  simp only [nbrs, Adj, List.mem_append, List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, or_false]
  constructor
  · intro h; split at h <;> split at h <;> simp at h <;> omega
  · intro h; split <;> split <;> simp <;> omega

def univ (L : Nat) : List (Nat × Nat) := (List.range L).flatMap fun r => (List.range L).map fun c => (r, c)

theorem mem_univ {L v} : v ∈ univ L ↔ v.1 < L ∧ v.2 < L := by
  obtain ⟨a, b⟩ := v; simp [univ]

theorem filter_le {α} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, q x → p x) →
    (l.filter q).length ≤ (l.filter p).length
  | [], _ => by simp
  | b :: l, h => by
    have := filter_le (l := l) fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hb := h b (by simp)
    simp only [List.filter_cons]; cases hq : q b <;> cases hp : p b <;> simp_all <;> omega

theorem filter_lt {α} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, q x → p x) →
    ∀ {y}, y ∈ l → p y → q y = false → (l.filter q).length < (l.filter p).length
  | [], _, _, hy, _, _ => by simp at hy
  | a :: l, h, y, hy, hp, hq => by
    have hl := fun x hx => h x (List.mem_cons_of_mem a hx)
    have ha := h a (by simp)
    simp only [List.filter_cons]
    rcases List.mem_cons.1 hy with rfl | hy
    · have := filter_le hl; simp [hp, hq]; omega
    · have := filter_lt hl hy hp hq; cases hq' : q a <;> cases hp' : p a <;> simp_all <;> omega

theorem fold_get {x : Nat} : ∀ (l : List (Nat × Nat)) (m : HashMap (Nat × Nat) Nat) w,
    (l.foldl (fun m v => m.insert v x) m)[w]? = if w ∈ l then some x else m[w]?
  | [], m, w => by simp
  | v :: l, m, w => by
    rw [List.foldl_cons, fold_get l, HashMap.getElem?_insert]
    by_cases h' : v = w
    · subst h'; simp
    · by_cases h : w ∈ l <;> simp [h, h', Ne.symm h']

section BFS

def next (ok : Nat × Nat → Bool) (vis : HashMap (Nat × Nat) Nat) (fr : List (Nat × Nat)) : List (Nat × Nat) :=
  fr.flatMap fun u => (nbrs u).filter fun v => ok u && ok v && vis[v]?.isNone

theorem mem_next (ok : Nat × Nat → Bool) {vis fr v} : v ∈ next ok vis fr ↔ ∃ u ∈ fr, Adj u v ∧ ok u ∧ ok v ∧ vis[v]? = none := by
  simp [next, mem_nbrs, and_assoc]

/-- Layer by layer: `vis` holds the cells found so far, `fr` those found at distance `k`. -/
def bfsGo (ok : Nat × Nat → Bool) (L : Nat) (hok : ∀ v, ok v → v.1 < L ∧ v.2 < L) (vis : HashMap (Nat × Nat) Nat) (fr : List (Nat × Nat)) (k : Nat) : HashMap (Nat × Nat) Nat :=
  if h : next ok vis fr = [] then vis
  else bfsGo ok L hok ((next ok vis fr).foldl (fun m v => m.insert v (k + 1)) vis) (next ok vis fr) (k + 1)
termination_by ((univ L).filter fun v => vis[v]?.isNone).length
decreasing_by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨u, -, -, -, hv1, hv2⟩ := (mem_next ok).1 hv
  refine filter_lt (fun x _ hx => ?_) (mem_univ.2 (hok v hv1)) (by simp [hv2]) (by simp [fold_get, hv])
  simp only [fold_get] at hx; split at hx <;> simp_all

def bfs (ok : Nat × Nat → Bool) (L : Nat) (hok : ∀ v, ok v → v.1 < L ∧ v.2 < L) (seeds : List (Nat × Nat)) : HashMap (Nat × Nat) Nat :=
  bfsGo ok L hok (seeds.foldl (fun m v => m.insert v 0) ∅) seeds 0

theorem bfsGo_spec (ok : Nat × Nat → Bool) (L : Nat) (hok : ∀ v, ok v → v.1 < L ∧ v.2 < L) (seeds : List (Nat × Nat)) :
    ∀ vis fr k, (∀ v x, vis[v]? = some x → x ≤ k ∧ ∃ s ∈ seeds, Walk ok s v x) →
    (∀ v, vis[v]? = some k ↔ v ∈ fr) →
    (∀ u v x, ok u → ok v → Adj u v → vis[u]? = some x → x < k → ∃ y, vis[v]? = some y ∧ y ≤ x + 1) →
    (∀ s ∈ seeds, vis[s]? = some 0) →
    let d := bfsGo ok L hok vis fr k
    (∀ s ∈ seeds, d[s]? = some 0) ∧ Lip ok (d[·]?) ∧ ∀ v x, d[v]? = some x → ∃ s ∈ seeds, Walk ok s v x := by
  intro vis fr k
  induction vis, fr, k using bfsGo.induct ok L hok with
  | case1 vis fr k h =>
    intro ha hb hc hd; rw [bfsGo]; simp only [h, ↓reduceDIte]
    refine ⟨hd, fun u v x hu hv huv hx => ?_, fun v x hx => (ha v x hx).2⟩
    rcases Nat.lt_or_ge x k with hlt | hge
    · exact hc u v x hu hv huv hx hlt
    · have hxk : x = k := by have := (ha u x hx).1; omega
      subst hxk
      cases hvv : vis[v]? with
      | none => exact absurd ((mem_next ok).2 ⟨u, (hb u).1 hx, huv, hu, hv, hvv⟩) (by rw [h]; simp)
      | some y => exact ⟨y, hvv, by have := (ha v y hvv).1; omega⟩
  | case2 vis fr k h ih =>
    intro ha hb hc hd; rw [bfsGo]; simp only [h, ↓reduceDIte]
    have hold : ∀ w y, vis[w]? = some y → w ∉ next ok vis fr := fun w y hw hn => by
      obtain ⟨-, -, -, -, -, h⟩ := (mem_next ok).1 hn; simp_all
    apply ih
    · intro v x hx; rw [fold_get] at hx; split at hx
      · rename_i hv; cases hx
        obtain ⟨u, hu, huv, hu1, hv1, -⟩ := (mem_next ok).1 hv
        obtain ⟨-, s, hs, w⟩ := ha u k ((hb u).2 hu)
        exact ⟨Nat.le_refl _, s, hs, .step w hu1 hv1 huv⟩
      · have := ha v x hx; exact ⟨by omega, this.2⟩
    · intro v; rw [fold_get]; split
      · simp_all
      · rename_i hv; simp only [hv, iff_false]; intro hx; have := (ha v _ hx).1; omega
    · intro u v x hu hv huv hx hlt; rw [fold_get] at hx ⊢; split at hx
      · cases hx; omega
      · rcases Nat.lt_or_ge x k with hlt' | hge
        · obtain ⟨y, hy, hle⟩ := hc u v x hu hv huv hx hlt'; exact ⟨y, by simp [hold v y hy, hy], hle⟩
        · have hxk : x = k := by omega
          subst hxk
          by_cases hvn : v ∈ next ok vis fr
          · exact ⟨x + 1, by simp [hvn], Nat.le_refl _⟩
          · cases hvv : vis[v]? with
            | none => exact absurd ((mem_next ok).2 ⟨u, (hb u).1 hx, huv, hu, hv, hvv⟩) hvn
            | some y => exact ⟨y, by simp [hvn], by have := (ha v y hvv).1; omega⟩
    · intro s hs; rw [fold_get]; simp [hold s 0 (hd s hs), hd s hs]

theorem bfs_spec (ok : Nat × Nat → Bool) (L : Nat) (hok : ∀ v, ok v → v.1 < L ∧ v.2 < L) (seeds : List (Nat × Nat)) :
    let d := bfs ok L hok seeds
    (∀ s ∈ seeds, d[s]? = some 0) ∧ Lip ok (d[·]?) ∧ ∀ v x, d[v]? = some x → ∃ s ∈ seeds, Walk ok s v x := by
  apply bfsGo_spec ok L hok <;> simp only [fold_get, HashMap.getElem?_empty]
  · intro v x h; split at h
    · cases h; exact ⟨Nat.le_refl _, v, by assumption, .nil _⟩
    · cases h
  · intro v; split <;> simp_all
  · intro _ _ _ _ _ _ _ h; omega
  · intro s hs; simp [hs]
end BFS

/-! ## Geometry of blocks inside blocks -/

/-- The doorway in the middle of side `q` (north, east, south, west) of an `L × L` block. -/
def port (L q : Nat) : Nat × Nat :=
  match q with | 0 => (0, L / 2) | 1 => (L / 2, L - 1) | 2 => (L - 1, L / 2) | _ => (L / 2, 0)

def onSide (L q : Nat) (a : Nat × Nat) : Prop :=
  match q with | 0 => a.1 = 0 | 1 => a.2 + 1 = L | 2 => a.1 + 1 = L | _ => a.2 = 0

instance (L q a) : Decidable (onSide L q a) := by unfold onSide; split <;> infer_instance

/-- Cell `a` of the sub-block in row `ij.1`, column `ij.2`. -/
def lift (L : Nat) (ij a : Nat × Nat) : Nat × Nat := (ij.1 * L + a.1, ij.2 * L + a.2)

/-- The neighbouring sub-block through side `q`. -/
def nb (n : Nat) (ij : Nat × Nat) : Nat → Option (Nat × Nat)
  | 0 => if 0 < ij.1 then some (ij.1 - 1, ij.2) else none
  | 1 => if ij.2 + 1 < n then some (ij.1, ij.2 + 1) else none
  | 2 => if ij.1 + 1 < n then some (ij.1 + 1, ij.2) else none
  | _ => if 0 < ij.2 then some (ij.1, ij.2 - 1) else none

def opp (q : Nat) : Nat := (q + 2) % 4

theorem dm {L i a : Nat} (ha : a < L) : (i * L + a) / L = i ∧ (i * L + a) % L = a := by
  have hL : 0 < L := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt ha, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]

theorem blk_eq {L i j a b : Nat} (ha : a < L) (hb : b < L) (h : i * L + a = j * L + b) : i = j ∧ a = b := by
  have h1 := dm (i := i) ha; have h2 := dm (i := j) hb; rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, h1.2.symm.trans h2.2⟩

theorem blk_succ {L i j a b : Nat} (ha : a < L) (hb : b < L) (h : i * L + a + 1 = j * L + b) :
    (i = j ∧ b = a + 1) ∨ (j = i + 1 ∧ a + 1 = L ∧ b = 0) := by
  by_cases h' : a + 1 < L
  · have := blk_eq h' hb (by omega : i * L + (a + 1) = j * L + b); omega
  · have e : (i + 1) * L + 0 = j * L + b := by rw [Nat.add_mul, Nat.one_mul]; omega
    have := blk_eq (by omega : 0 < L) hb e; omega

theorem lt_blk {L n i a : Nat} (hi : i < n) (ha : a < L) : i * L + a < L * n :=
  calc i * L + a < (i + 1) * L := by rw [Nat.add_mul, Nat.one_mul]; omega
    _ ≤ n * L := Nat.mul_le_mul_right L hi
    _ = L * n := Nat.mul_comm _ _

theorem decomp {L n : Nat} (hL : 0 < L) (v : Nat × Nat) (h1 : v.1 < L * n) (h2 : v.2 < L * n) :
    ∃ i j a b, i < n ∧ j < n ∧ a < L ∧ b < L ∧ v = lift L (i, j) (a, b) := by
  have lt : ∀ x, x < L * n → x / L < n := fun x hx => Nat.lt_of_not_le fun h => by
    have := Nat.mul_le_mul_right L h; have := Nat.div_add_mod' x L; rw [Nat.mul_comm L n] at hx; omega
  exact ⟨v.1 / L, v.2 / L, v.1 % L, v.2 % L, lt _ h1, lt _ h2, Nat.mod_lt _ hL, Nat.mod_lt _ hL,
    by obtain ⟨x, y⟩ := v; simp only [lift, Nat.div_add_mod']⟩

theorem cross {L n i j i' j' a b a' b' : Nat} (hi' : i' < n) (hj' : j' < n)
    (ha : a < L) (hb : b < L) (ha' : a' < L) (hb' : b' < L)
    (h : Adj (lift L (i, j) (a, b)) (lift L (i', j') (a', b'))) (hne : (i, j) ≠ (i', j')) :
    ∃ q < 4, nb n (i, j) q = some (i', j') ∧ onSide L q (a, b) ∧ onSide L (opp q) (a', b') ∧
      (q % 2 = 0 → b = b') ∧ (q % 2 = 1 → a = a') := by
  simp only [Adj, lift] at h
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · obtain ⟨rfl, rfl⟩ := blk_eq ha ha' h1
    rcases blk_succ hb hb' h2 with ⟨rfl, -⟩ | ⟨rfl, h3, rfl⟩
    · exact absurd rfl hne
    · exact ⟨1, by omega, by simp [nb, hj'], by simp [onSide]; omega, by simp [onSide, opp], by omega, fun _ => rfl⟩
  · obtain ⟨rfl, rfl⟩ := blk_eq ha ha' h1
    rcases blk_succ hb' hb h2 with ⟨rfl, -⟩ | ⟨rfl, h3, rfl⟩
    · exact absurd rfl hne
    · exact ⟨3, by omega, by simp [nb], by simp [onSide], by simp [onSide, opp]; omega, by omega, fun _ => rfl⟩
  · obtain ⟨rfl, rfl⟩ := blk_eq hb hb' h1
    rcases blk_succ ha ha' h2 with ⟨rfl, -⟩ | ⟨rfl, h3, rfl⟩
    · exact absurd rfl hne
    · exact ⟨2, by omega, by simp [nb, hi'], by simp [onSide]; omega, by simp [onSide, opp], fun _ => rfl, by omega⟩
  · obtain ⟨rfl, rfl⟩ := blk_eq hb hb' h1
    rcases blk_succ ha' ha h2 with ⟨rfl, -⟩ | ⟨rfl, h3, rfl⟩
    · exact absurd rfl hne
    · exact ⟨0, by omega, by simp [nb], by simp [onSide], by simp [onSide, opp]; omega, fun _ => rfl, by omega⟩

theorem facing {L n : Nat} (hL : 1 ≤ L) {ij ij' : Nat × Nat} {q : Nat} (hq : q < 4) (h : nb n ij q = some ij') :
    Adj (lift L ij (port L q)) (lift L ij' (port L (opp q))) := by
  obtain ⟨i, j⟩ := ij
  match q, hq, h with
  | 0, _, h =>
    simp only [nb] at h; split at h <;> cases h
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp [lift, port, opp, Adj, Nat.add_mul]; omega
  | 1, _, h => simp only [nb] at h; split at h <;> cases h; simp [lift, port, opp, Adj, Nat.add_mul]; omega
  | 2, _, h => simp only [nb] at h; split at h <;> cases h; simp [lift, port, opp, Adj, Nat.add_mul]; omega
  | 3, _, h =>
    simp only [nb] at h; split at h <;> cases h
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    simp [lift, port, opp, Adj, Nat.add_mul]; omega

theorem nb_lt {n i j q ij'} (hi : i < n) (hj : j < n) (h : nb n (i, j) q = some ij') : ij'.1 < n ∧ ij'.2 < n := by
  match q, h with
  | 0, h | 1, h | 2, h | _ + 3, h => simp only [nb] at h; split at h <;> cases h; simp; omega

theorem side_port {L q r : Nat} (hL : 3 ≤ L) (hq : q < 4) (hr : r < 4) (h : onSide L q (port L r)) : r = q := by
  match q, r, hq, hr with
  | 0, 0, _, _ | 1, 1, _, _ | 2, 2, _, _ | 3, 3, _, _ => rfl
  | 0, 1, _, _ | 0, 2, _, _ | 0, 3, _, _ | 1, 0, _, _ | 1, 2, _, _ | 1, 3, _, _
  | 2, 0, _, _ | 2, 1, _, _ | 2, 3, _, _ | 3, 0, _, _ | 3, 1, _, _ | 3, 2, _, _ => simp [onSide, port] at h; omega

theorem port_side {L q : Nat} (hL : 1 ≤ L) (hq : q < 4) : onSide L q (port L q) := by
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp [onSide, port] <;> omega

theorem port_lt {L q : Nat} (hL : 1 ≤ L) : (port L q).1 < L ∧ (port L q).2 < L := by
  unfold port; split <;> simp <;> (try omega)

theorem port_big {n L q : Nat} (hn : n % 2 = 1) (hL : L % 2 = 1) (hq : q < 4) :
    port (L * n) q = lift L (port n q) (port L q) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = 2 * c + 1 := ⟨n / 2, by omega⟩
  have e : L * (2 * c + 1) = 2 * (c * L) + L := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm L (2 * c), Nat.mul_assoc]
  have h1 : (2 * c + 1) / 2 = c := by omega
  have h2 : 2 * c + 1 - 1 = 2 * c := by omega
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ => simp only [port, lift, e, h1, h2, Nat.mul_assoc, Prod.mk.injEq] <;> omega

theorem side_lift {L n q i j a b : Nat} (hL : 1 ≤ L) (hi : i < n) (hj : j < n) (ha : a < L) (hb : b < L)
    (hq : q < 4) (h : onSide (L * n) q (lift L (i, j) (a, b))) : onSide n q (i, j) ∧ onSide L q (a, b) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : L * (m + 1) = m * L + (L - 1) + 1 := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]; omega
  have z : ∀ x, x * L = 0 → x = 0 := fun x h => (Nat.mul_eq_zero.1 h).resolve_right (by omega)
  match q, hq with
  | 0, _ => simp only [onSide, lift] at h ⊢; exact ⟨z i (by omega), by omega⟩
  | 1, _ => simp only [onSide, lift, e] at h ⊢; have := blk_eq hb (by omega : L - 1 < L) (by omega : j * L + b = m * L + (L - 1)); omega
  | 2, _ => simp only [onSide, lift, e] at h ⊢; have := blk_eq ha (by omega : L - 1 < L) (by omega : i * L + a = m * L + (L - 1)); omega
  | 3, _ => simp only [onSide, lift] at h ⊢; exact ⟨z j (by omega), by omega⟩

theorem odd_pow {n : Nat} (hn : n % 2 = 1) (k : Nat) : n ^ k % 2 = 1 := by
  rw [Nat.pow_mod, hn, Nat.one_pow]

theorem big_pow {n : Nat} (h3 : 3 ≤ n) (k : Nat) : 3 ≤ n ^ (k + 1) :=
  Nat.le_trans (by simpa using h3) (Nat.pow_le_pow_right (by omega) (by omega : 1 ≤ k + 1))

section
variable {rs : HashMap Char Room} {n : Nat}

theorem ok_range {k X v} (h : ok rs n k X v = true) : v.1 < n ^ (k + 1) ∧ v.2 < n ^ (k + 1) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h; exact ⟨h.1.1, h.1.2⟩

theorem ok_lift {k X i j} {a : Nat × Nat} (hi : i < n) (hj : j < n) (ha : a.1 < n ^ (k + 1)) (hb : a.2 < n ^ (k + 1)) :
    ok rs n (k + 1) X (lift (n ^ (k + 1)) (i, j) a) = ok rs n k (tmplAt rs X i j) a := by
  have e : n ^ (k + 1 + 1) = n ^ (k + 1) * n := Nat.pow_succ _ _
  simp only [ok, lift, e, opn, (dm ha).1, (dm ha).2, (dm hb).1, (dm hb).2, lt_blk hi ha, lt_blk hj hb, ha, hb,
    decide_true, Bool.true_and]

theorem lift_walk {k X i j} (hi : i < n) (hj : j < n) {a b m} (w : Walk (ok rs n k (tmplAt rs X i j)) a b m) :
    Walk (ok rs n (k + 1) X) (lift (n ^ (k + 1)) (i, j) a) (lift (n ^ (k + 1)) (i, j) b) m :=
  w.map _ (fun v hv => by have := ok_range hv; rw [ok_lift hi hj this.1 this.2]; exact hv)
    (fun a b h => by simp only [Adj, lift] at h ⊢; omega)
end

/-! ## Distances by levels

For each room `X`, level `k` and source `s` (a doorway `0..3`, or `4`: the whole west side), `psi` labels
the cells of the level-`k` block of `X` with their distance from the source inside the block. Level 0
is a breadth-first search; level `k + 1` combines the labels of the sub-blocks with `B`, distances from
the source to the doorways of each sub-block. All of it is only computed at the doorways; checks then
make it exact everywhere (`Good`). -/

structure Lvl where
  B : HashMap (Char × Nat) (Array (Option Nat)) := {}
  M : HashMap (Char × Nat × Nat) Nat := {}
  po : HashMap (Char × Nat) Bool := {}
deriving Inhabited

/-- From source `s`, distance to doorway `q` of sub-block `ij`. -/
def Lvl.b (l : Lvl) (n : Nat) (X : Char) (s : Nat) (ij : Nat × Nat) (q : Nat) : Option Nat :=
  ((l.B[(X, s)]?).bind fun a => a[(ij.1 * n + ij.2) * 4 + q]?).join
/-- From source `s`, distance to doorway `q` of the block. -/
def Lvl.m (l : Lvl) (X : Char) (s q : Nat) : Option Nat := l.M[(X, s, q)]?
/-- Is doorway `q` of the block open? -/
def Lvl.p (l : Lvl) (X : Char) (q : Nat) : Bool := l.po.getD (X, q) false

def seeds (rs : HashMap Char Room) (n : Nat) (X : Char) (s : Nat) : List (Nat × Nat) :=
  if s < 4 then [port n s] else (List.range n).filterMap fun r => if ok rs n 0 X (r, 0) then some (r, 0) else none

def dist0 (rs : HashMap Char Room) (n : Nat) (X : Char) (s : Nat) : HashMap (Nat × Nat) Nat :=
  bfs (ok rs n 0 X) (n ^ (0 + 1)) (fun _ h => ok_range h) (seeds rs n X s)

def psi (rs : HashMap Char Room) (n : Nat) (ls : Nat → Lvl) : Nat → Char → Nat → Nat × Nat → Option Nat
  | 0, X, s, v => (dist0 rs n X s)[v]?
  | k + 1, X, s, v =>
    let A := tmplAt rs X (v.1 / n ^ (k + 1)) (v.2 / n ^ (k + 1))
    let a := (v.1 % n ^ (k + 1), v.2 % n ^ (k + 1))
    ominL ((if s = 4 ∧ v.2 / n ^ (k + 1) = 0 then psi rs n ls k A 4 a else none) ::
      (List.range 4).map fun q => oadd ((ls (k + 1)).b n X s (v.1 / n ^ (k + 1), v.2 / n ^ (k + 1)) q) (psi rs n ls k A q a))

def Start (ok : Nat × Nat → Bool) (L s : Nat) (a : Nat × Nat) : Prop :=
  if s < 4 then a = port L s else a.2 = 0 ∧ a.1 < L ∧ ok a = true

/-- `ψ` is the exact distance from source `s` within a block of width `L`, `none` on doorless
sides, and `M` gives its values at the four doorways. -/
structure Good (ok : Nat × Nat → Bool) (L s : Nat) (ψ : Nat × Nat → Option Nat) (M : Nat → Option Nat) : Prop where
  lip : Lip ok ψ
  real : ∀ v d, v.1 < L → v.2 < L → ψ v = some d → ∃ a, Start ok L s a ∧ Walk ok a v d
  src0 : ∀ a, Start ok L s a → ok a → ψ a = some 0
  dead : ∀ e q, q < 4 → e.1 < L → e.2 < L → onSide L q e → (∀ r < 4, e ≠ port L r) → ¬(s = 4 ∧ e.2 = 0) → ψ e = none
  mat : ∀ q < 4, ψ (port L q) = M q

/-- A cell on the edge of an `n × n` block that is not a doorway (nor, for source 4, on the west side). -/
def wallCell (n s : Nat) (v : Nat × Nat) : Bool :=
  (v.1 == 0 || v.1 + 1 == n || v.2 == 0 || v.2 + 1 == n) && (List.range 4).all (fun p => v != port n p) &&
    !(s == 4 && v.2 == 0)

theorem wallCell_of {n s q : Nat} {v : Nat × Nat} (hq : q < 4) (h : onSide n q v) (hp : ∀ p < 4, v ≠ port n p)
    (hs : ¬(s = 4 ∧ v.2 = 0)) : wallCell n s v = true := by
  unfold wallCell; rw [Bool.and_eq_true, Bool.and_eq_true]; refine ⟨⟨?_, ?_⟩, ?_⟩
  · match q, hq, h with
    | 0, _, h | 1, _, h | 2, _, h | 3, _, h => simp only [onSide] at h; simp [h]
  · exact List.all_eq_true.2 fun p hp' => by simpa using hp p (List.mem_range.1 hp')
  · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; omega

def Check0 (n : Nat) (d : HashMap (Nat × Nat) Nat) (M : Nat → Option Nat) (s : Nat) : Prop :=
  (∀ r < n, ∀ c < n, wallCell n s (r, c) = true → d[(r, c)]? = none) ∧ ∀ q < 4, M q = d[port n q]?

instance (n : Nat) (d : HashMap (Nat × Nat) Nat) (M : Nat → Option Nat) (s : Nat) : Decidable (Check0 n d M s) := by unfold Check0; infer_instance

theorem good0 {rs : HashMap Char Room} {n X s ls} (hc : Check0 n (dist0 rs n X s) ((ls 0 : Lvl).m X s) s) :
    Good (ok rs n 0 X) (n ^ (0 + 1)) s (psi rs n ls 0 X s) ((ls 0).m X s) := by
  have e1 : n ^ (0 + 1) = n := by simp
  obtain ⟨h0, hl, hr⟩ := bfs_spec (ok rs n 0 X) (n ^ (0 + 1)) (fun _ h => ok_range h) (seeds rs n X s)
  have hseed : ∀ a, a ∈ seeds rs n X s ↔ Start (ok rs n 0 X) (n ^ (0 + 1)) s a := fun a => by
    simp only [seeds, Start, e1]; split
    · simp
    · simp only [List.mem_filterMap, List.mem_range]; constructor
      · rintro ⟨r, hr, h⟩; split at h <;> cases h; exact ⟨rfl, hr, by assumption⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨a.1, h2, by rw [show (a.1, 0) = a from Prod.ext rfl h1.symm] at *; simp [h3]⟩
  refine ⟨hl, fun v d _ _ h => ?_, fun a ha _ => h0 a ((hseed a).2 ha), fun e q hq h1 h2 hs hp hw => ?_, fun q hq => ?_⟩
  · obtain ⟨a, ha, w⟩ := hr v d h; exact ⟨a, (hseed a).1 ha, w⟩
  · rw [e1] at h1 h2 hp hs; exact hc.1 e.1 h1 e.2 h2 (wallCell_of hq hs hp hw)
  · show (dist0 rs n X s)[port (n ^ (0 + 1)) q]? = _; rw [e1, hc.2 q hq]

section Checks
variable (rs : HashMap Char Room) (n : Nat) (prev cur : Lvl) (X : Char) (s : Nat)

/-- The label at doorway `q` of sub-block `ij`, from the doorway labels of the level below. -/
def val (ij : Nat × Nat) (q : Nat) : Option Nat :=
  ominL ((if s = 4 ∧ ij.2 = 0 then prev.m (tmplAt rs X ij.1 ij.2) 4 q else none) ::
    (List.range 4).map fun r => oadd (cur.b n X s ij r) (prev.m (tmplAt rs X ij.1 ij.2) r q))

/-- Stepping through doorway `q` into the next sub-block costs at most one more. -/
def r2B (ij : Nat × Nat) (q : Nat) : Bool :=
  match nb n ij q with
  | none => true
  | some ij' => !(prev.p (tmplAt rs X ij.1 ij.2) q && prev.p (tmplAt rs X ij'.1 ij'.2) (opp q)) ||
      ole (cur.b n X s ij' (opp q)) (oadd (cur.b n X s ij q) (some 1))

/-- Every finite entry is a start, or is reached from a smaller entry. -/
def realB (ij : Nat × Nat) (q : Nat) : Bool :=
  match cur.b n X s ij q with
  | none => true
  | some d => (decide (s < 4) && ij == port n s && q == s && d == 0) ||
      (s == 4 && ij.2 == 0 && prev.m (tmplAt rs X ij.1 ij.2) 4 q == some d) ||
      (List.range 4).any (fun r => match cur.b n X s ij r, prev.m (tmplAt rs X ij.1 ij.2) r q with
        | some d', some w => decide (d' < d) && d' + w == d
        | _, _ => false) ||
      (match nb n ij q with
        | some ij' => prev.p (tmplAt rs X ij.1 ij.2) q && prev.p (tmplAt rs X ij'.1 ij'.2) (opp q) &&
            cur.b n X s ij' (opp q) == some (d - 1) && decide (0 < d)
        | none => false)

def sideB (q : Nat) (ij : Nat × Nat) : Bool := decide (onSide n q ij) && ij != port n q && !(s == 4 && q == 3)

def StepOK : Prop :=
  (s < 4 → cur.b n X s (port n s) s = some 0) ∧
  (s = 4 → ∀ i < n, ∀ q < 4, ole (cur.b n X s (i, 0) q) (prev.m (tmplAt rs X i 0) 4 q) = true) ∧
  (∀ i < n, ∀ j < n, ∀ q < 4, ∀ r < 4,
    ole (cur.b n X s (i, j) r) (oadd (cur.b n X s (i, j) q) (prev.m (tmplAt rs X i j) q r)) = true) ∧
  (∀ i < n, ∀ j < n, ∀ q < 4, r2B rs n prev cur X s (i, j) q = true) ∧
  (∀ i < n, ∀ j < n, ∀ q < 4, realB rs n prev cur X s (i, j) q = true) ∧
  (∀ i < n, ∀ j < n, ∀ q < 4, sideB n s q (i, j) = true → val rs n prev cur X s (i, j) q = none) ∧
  (∀ q < 4, cur.m X s q = val rs n prev cur X s (port n q) q)

instance : Decidable (StepOK rs n prev cur X s) := by
  unfold StepOK; repeat' apply instDecidableAnd
  all_goals infer_instance

theorem r2B_spec {ij ij' q x} (h : r2B rs n prev cur X s ij q = true) (hnb : nb n ij q = some ij')
    (h1 : prev.p (tmplAt rs X ij.1 ij.2) q = true) (h2 : prev.p (tmplAt rs X ij'.1 ij'.2) (opp q) = true)
    (hx : cur.b n X s ij q = some x) : ∃ y, cur.b n X s ij' (opp q) = some y ∧ y ≤ x + 1 := by
  simp only [r2B, hnb, h1, h2, hx, oadd, Option.bind_some, Option.map_some, Bool.and_self, Bool.not_true,
    Bool.false_or] at h
  exact ole_some h

theorem realB_spec {ij q d} (h : realB rs n prev cur X s ij q = true) (hd : cur.b n X s ij q = some d) :
    (s < 4 ∧ ij = port n s ∧ q = s ∧ d = 0) ∨ (s = 4 ∧ ij.2 = 0 ∧ prev.m (tmplAt rs X ij.1 ij.2) 4 q = some d) ∨
    (∃ r < 4, ∃ d' w, cur.b n X s ij r = some d' ∧ prev.m (tmplAt rs X ij.1 ij.2) r q = some w ∧ d' < d ∧ d' + w = d) ∨
    (∃ ij', nb n ij q = some ij' ∧ prev.p (tmplAt rs X ij.1 ij.2) q = true ∧
      prev.p (tmplAt rs X ij'.1 ij'.2) (opp q) = true ∧ cur.b n X s ij' (opp q) = some (d - 1) ∧ 0 < d) := by
  simp only [realB, hd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true,
    List.mem_range] at h
  rcases h with ((h | h) | ⟨r, hr, h⟩) | h
  · exact .inl ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  · exact .inr (.inl ⟨h.1.1, h.1.2, h.2⟩)
  · refine .inr (.inr (.inl ⟨r, hr, ?_⟩))
    split at h
    · rename_i d' w h1 h2; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h; exact ⟨d', w, h1, h2, h⟩
    · cases h
  · refine .inr (.inr (.inr ?_))
    split at h
    · rename_i ij' hnb; simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      exact ⟨ij', hnb, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
    · cases h
end Checks

section Step
variable {rs : HashMap Char Room} {n : Nat} {ls : Nat → Lvl} {k : Nat} {X : Char} {s : Nat}

def terms (rs : HashMap Char Room) (n : Nat) (ls : Nat → Lvl) (k : Nat) (X : Char) (s : Nat) (ij a : Nat × Nat) :
    List (Option Nat) :=
  (if s = 4 ∧ ij.2 = 0 then psi rs n ls k (tmplAt rs X ij.1 ij.2) 4 a else none) ::
    (List.range 4).map fun q => oadd ((ls (k + 1)).b n X s ij q) (psi rs n ls k (tmplAt rs X ij.1 ij.2) q a)

theorem psi_lift (ij a : Nat × Nat) (ha : a.1 < n ^ (k + 1)) (hb : a.2 < n ^ (k + 1)) :
    psi rs n ls (k + 1) X s (lift (n ^ (k + 1)) ij a) = ominL (terms rs n ls k X s ij a) := by
  simp only [psi, lift, (dm ha).1, (dm ha).2, (dm hb).1, (dm hb).2, terms]

theorem mem_terms {ij a y} : some y ∈ terms rs n ls k X s ij a ↔
    (s = 4 ∧ ij.2 = 0 ∧ psi rs n ls k (tmplAt rs X ij.1 ij.2) 4 a = some y) ∨
    ∃ q < 4, oadd ((ls (k + 1)).b n X s ij q) (psi rs n ls k (tmplAt rs X ij.1 ij.2) q a) = some y := by
  simp only [terms, List.mem_cons, List.mem_map, List.mem_range]
  constructor
  · rintro (h | ⟨q, hq, h⟩)
    · split at h
      · exact .inl ⟨‹_ ∧ _›.1, ‹_ ∧ _›.2, h.symm⟩
      · cases h
    · exact .inr ⟨q, hq, h⟩
  · rintro (⟨h1, h2, h⟩ | ⟨q, hq, h⟩)
    · refine .inl ?_; split
      · exact h.symm
      · rename_i hn; exact absurd ⟨h1, h2⟩ hn
    · exact .inr ⟨q, hq, h⟩
end Step

theorem port_opp {L q a b a' b' : Nat} (hq : q < 4) (h : (a, b) = port L q) (h' : onSide L (opp q) (a', b'))
    (hr : q % 2 = 0 → b = b') (hc : q % 2 = 1 → a = a') : (a', b') = port L (opp q) := by
  match q, hq with
  | 0, _ | 1, _ | 2, _ | 3, _ =>
    simp only [port, opp, onSide, Prod.mk.injEq] at h h' ⊢; omega

section StepProof
variable {rs : HashMap Char Room} {n : Nat} {ls : Nat → Lvl} {k : Nat} {X : Char} {s : Nat}
  (hn : n % 2 = 1) (h3 : 3 ≤ n) (hs5 : s < 5)
  (IH : ∀ i < n, ∀ j < n, ∀ t < 5, Good (ok rs n k (tmplAt rs X i j)) (n ^ (k + 1)) t
    (psi rs n ls k (tmplAt rs X i j) t) ((ls k).m (tmplAt rs X i j) t))
  (IP : ∀ i < n, ∀ j < n, ∀ q < 4,
    (ls k).p (tmplAt rs X i j) q = ok rs n k (tmplAt rs X i j) (port (n ^ (k + 1)) q))
  (hc : StepOK rs n (ls k) (ls (k + 1)) X s)
include hn h3 hs5 IH IP hc

omit hn h3 hs5 IP hc in
theorem terms_port {i j : Nat} (hi : i < n) (hj : j < n) {q} (hq : q < 4) :
    ominL (terms rs n ls k X s (i, j) (port (n ^ (k + 1)) q)) = val rs n (ls k) (ls (k + 1)) X s (i, j) q := by
  have hm := fun t (ht : t < 5) => (IH i hi j hj t ht).mat q hq
  simp only [terms, val]
  have e1 : (if s = 4 ∧ j = 0 then psi rs n ls k (tmplAt rs X i j) 4 (port (n ^ (k + 1)) q) else none) =
      (if s = 4 ∧ j = 0 then (ls k).m (tmplAt rs X i j) 4 q else none) := by rw [hm 4 (by omega)]
  rw [e1, List.map_congr_left fun r hr => by rw [hm r (by simp at hr; omega)]]

theorem st_breal : ∀ d i j q, i < n → j < n → q < 4 → (ls (k + 1)).b n X s (i, j) q = some d →
    ∃ a, Start (ok rs n (k + 1) X) (n ^ (k + 1 + 1)) s a ∧
      Walk (ok rs n (k + 1) X) a (lift (n ^ (k + 1)) (i, j) (port (n ^ (k + 1)) q)) d := by
  have hL1 : 1 ≤ n ^ (k + 1) := by have := big_pow h3 k; omega
  have e2 : n ^ (k + 1 + 1) = n ^ (k + 1) * n := Nat.pow_succ _ _
  have pl := fun q => port_lt (L := n ^ (k + 1)) (q := q) hL1
  intro d; induction d using Nat.strongRecOn with
  | ind d ihd =>
  intro i j q hi hj hq hb
  rcases realB_spec rs n (ls k) (ls (k + 1)) X s (hc.2.2.2.2.1 i hi j hj q hq) hb with
    ⟨hs4, hij, rfl, rfl⟩ | ⟨rfl, hj0, hm⟩ | ⟨r, hr, d', w, h1, h2, hlt, rfl⟩ | ⟨ij', hnb, hp1, hp2, h1, hd⟩
  · refine ⟨port (n ^ (k + 1 + 1)) q, by simp [Start, hs4], ?_⟩
    rw [e2, port_big hn (odd_pow hn _) hq, ← hij]; exact .nil _
  · simp only at hj0; subst hj0
    have := (IH i hi 0 hj 4 (by omega)).mat q hq; rw [hm] at this
    obtain ⟨a', ha, w⟩ := (IH i hi 0 hj 4 (by omega)).real _ d (pl q).1 (pl q).2 this
    simp only [Start, Nat.lt_irrefl, ↓reduceIte] at ha ⊢
    refine ⟨lift (n ^ (k + 1)) (i, 0) a', ⟨by simp [lift, ha.1], ?_, ?_⟩, lift_walk hi hj w⟩
    · rw [e2]; exact lt_blk hi ha.2.1
    · rw [ok_lift hi hj ha.2.1 (by omega)]; exact ha.2.2
  · obtain ⟨a, hs, w1⟩ := ihd d' hlt i j r hi hj hr h1
    have hmat := (IH i hi j hj r (by omega)).mat q hq; rw [h2] at hmat
    obtain ⟨a'', hst, w2⟩ := (IH i hi j hj r (by omega)).real _ w (pl q).1 (pl q).2 hmat
    simp only [Start, hr, ↓reduceIte] at hst; subst hst
    exact ⟨a, hs, w1.trans (lift_walk hi hj w2)⟩
  · obtain ⟨hi', hj'⟩ := nb_lt hi hj hnb
    obtain ⟨a, hs, w1⟩ := ihd (d - 1) (by omega) ij'.1 ij'.2 (opp q) hi' hj' (by unfold opp; omega) h1
    have ok1 : ok rs n (k + 1) X (lift (n ^ (k + 1)) (i, j) (port (n ^ (k + 1)) q)) = true := by
      rw [ok_lift hi hj (pl q).1 (pl q).2, ← IP i hi j hj q hq]; exact hp1
    have ok2 : ok rs n (k + 1) X (lift (n ^ (k + 1)) ij' (port (n ^ (k + 1)) (opp q))) = true := by
      rw [ok_lift hi' hj' (pl _).1 (pl _).2, ← IP _ hi' _ hj' _ (by unfold opp; omega)]; exact hp2
    have := Walk.step w1 ok2 ok1 (facing hL1 hq hnb).symm
    rw [show d - 1 + 1 = d by omega] at this; exact ⟨a, hs, this⟩

omit IP in
theorem st_src0 : ∀ a, Start (ok rs n (k + 1) X) (n ^ (k + 1 + 1)) s a → ok rs n (k + 1) X a →
    psi rs n ls (k + 1) X s a = some 0 := by
  have hL1 : 1 ≤ n ^ (k + 1) := by have := big_pow h3 k; omega
  have e2 : n ^ (k + 1 + 1) = n ^ (k + 1) * n := Nat.pow_succ _ _
  intro a hst hok
  unfold Start at hst; split at hst
  · rename_i hs4; subst hst
    have hpn := port_lt (L := n) (q := s) (by omega); have hpL := port_lt (L := n ^ (k + 1)) (q := s) hL1
    rw [e2, port_big hn (odd_pow hn _) hs4] at hok ⊢
    rw [psi_lift _ _ hpL.1 hpL.2]
    rw [ok_lift hpn.1 hpn.2 hpL.1 hpL.2] at hok
    have h0 := (IH _ hpn.1 _ hpn.2 s (by omega)).src0 _ (by simp [Start, hs4]) hok
    obtain ⟨c, hc', hle⟩ := ominL_le (a := 0) (mem_terms.2 (.inr ⟨s, hs4, by rw [hc.1 hs4, h0]; rfl⟩))
    rw [hc']; congr; omega
  · rename_i hs4
    have hs : s = 4 := by omega
    obtain ⟨i, j, a1, b1, hi, hj, ha1, hb1, rfl⟩ := decomp (L := n ^ (k + 1)) (n := n) (by omega) a (by rw [← e2]; exact hst.2.1)
      (by have := hst.1; have := Nat.mul_pos (by omega : 0 < n ^ (k + 1)) (by omega : 0 < n); omega)
    have hz : j = 0 ∧ b1 = 0 := by
      have := hst.1; simp only [lift] at this
      exact ⟨(Nat.mul_eq_zero.1 (by omega : j * n ^ (k + 1) = 0)).resolve_right (by omega), by omega⟩
    obtain ⟨rfl, rfl⟩ := hz
    rw [psi_lift _ _ ha1 hb1]
    rw [ok_lift hi hj ha1 hb1] at hok
    have h0 := (IH i hi 0 hj 4 (by omega)).src0 _ (by simp [Start, ha1, hok]) hok
    obtain ⟨c, hc', hle⟩ := ominL_le (a := 0) (mem_terms (ij := (i, 0)).2 (.inl ⟨hs, rfl, h0⟩))
    rw [hc']; congr; omega

theorem st_real : ∀ v d, v.1 < n ^ (k + 1 + 1) → v.2 < n ^ (k + 1 + 1) → psi rs n ls (k + 1) X s v = some d →
    ∃ a, Start (ok rs n (k + 1) X) (n ^ (k + 1 + 1)) s a ∧ Walk (ok rs n (k + 1) X) a v d := by
  have hL1 : 1 ≤ n ^ (k + 1) := by have := big_pow h3 k; omega
  have e2 : n ^ (k + 1 + 1) = n ^ (k + 1) * n := Nat.pow_succ _ _
  intro v d h1 h2 h
  rw [e2] at h1 h2
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := decomp (L := n ^ (k + 1)) (n := n) (by omega) v h1 h2
  rw [psi_lift _ _ ha hb] at h
  rcases mem_terms.1 (ominL_mem h) with ⟨hs, hj0, hψ⟩ | ⟨q, hq, hψ⟩
  · simp only at hj0; subst hj0
    obtain ⟨a', ha', w⟩ := (IH i hi 0 hj 4 (by omega)).real _ d ha hb hψ
    simp only [Start, Nat.lt_irrefl, ↓reduceIte] at ha'
    refine ⟨lift (n ^ (k + 1)) (i, 0) a', ?_, lift_walk hi hj w⟩
    simp only [Start, hs, Nat.lt_irrefl, ↓reduceIte]
    refine ⟨by simp [lift, ha'.1], ?_, ?_⟩
    · rw [e2]; exact lt_blk hi ha'.2.1
    · rw [ok_lift hi hj ha'.2.1 (by omega)]; exact ha'.2.2
  · obtain ⟨x, y, hx, hy, rfl⟩ := oadd_eq.1 hψ
    obtain ⟨a0, hs0, w1⟩ := st_breal hn h3 hs5 IH IP hc x i j q hi hj hq hx
    obtain ⟨a'', hst, w2⟩ := (IH i hi j hj q (by omega)).real _ y ha hb hy
    simp only [Start, hq, ↓reduceIte] at hst; subst hst
    exact ⟨a0, hs0, w1.trans (lift_walk hi hj w2)⟩

theorem st_lip : Lip (ok rs n (k + 1) X) (psi rs n ls (k + 1) X s) := by
  have hL3 := big_pow h3 k
  have hL1 : 1 ≤ n ^ (k + 1) := by omega
  have e2 : n ^ (k + 1 + 1) = n ^ (k + 1) * n := Nat.pow_succ _ _
  have pl := fun q => port_lt (L := n ^ (k + 1)) (q := q) hL1
  intro u v x hu hv huv hx
  by_cases hsv : s = 4 ∧ v.2 = 0
  · refine ⟨0, st_src0 hn h3 hs5 IH hc v ?_ hv, by omega⟩
    have := ok_range hv; simp only [Start, hsv.1, Nat.lt_irrefl, ↓reduceIte]; exact ⟨hsv.2, this.1, hv⟩
  have bu := ok_range hu; have bv := ok_range hv; rw [e2] at bu bv
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := decomp (L := n ^ (k + 1)) (n := n) (by omega) u bu.1 bu.2
  obtain ⟨i', j', a', b', hi', hj', ha', hb', rfl⟩ := decomp (L := n ^ (k + 1)) (n := n) (by omega) v bv.1 bv.2
  rw [ok_lift hi hj ha hb] at hu; rw [ok_lift hi' hj' ha' hb'] at hv
  rw [psi_lift _ _ ha hb] at hx; rw [psi_lift _ _ ha' hb']
  by_cases same : (i, j) = (i', j')
  · simp only [Prod.mk.injEq] at same; obtain ⟨rfl, rfl⟩ := same
    have hab : Adj (a, b) (a', b') := by simp only [Adj, lift] at huv ⊢; omega
    rcases mem_terms.1 (ominL_mem hx) with ⟨hs, hj0, hψ⟩ | ⟨q, hq, hψ⟩
    · obtain ⟨y, hy, hle⟩ := (IH i hi j hj 4 (by omega)).lip _ _ _ hu hv hab hψ
      obtain ⟨c, hc', hle'⟩ := ominL_le (mem_terms.2 (.inl ⟨hs, hj0, hy⟩))
      exact ⟨c, hc', by omega⟩
    · obtain ⟨z, w, hz, hw, rfl⟩ := oadd_eq.1 hψ
      obtain ⟨y, hy, hle⟩ := (IH i hi j hj q (by omega)).lip _ _ _ hu hv hab hw
      obtain ⟨c, hc', hle'⟩ := ominL_le (a := z + y) (mem_terms.2 (.inr ⟨q, hq, by rw [hz, hy]; rfl⟩))
      exact ⟨c, hc', by omega⟩
  obtain ⟨q, hq, hnb, hside, hside', hrow, hcol⟩ := cross hi' hj' ha hb ha' hb' huv same
  -- the step leaves sub-block (i, j) through its doorway q, and the label there bounds the sub-block's entry
  have key : (a, b) = port (n ^ (k + 1)) q ∧ ∃ y, (ls (k + 1)).b n X s (i, j) q = some y ∧ y ≤ x := by
    have isport : ∀ t < 5, (t < 4 ∨ b ≠ 0) → ∀ z, psi rs n ls k (tmplAt rs X i j) t (a, b) = some z →
        (a, b) = port (n ^ (k + 1)) q := fun t ht ht' z hz => by
      by_cases hp : ∃ r < 4, (a, b) = port (n ^ (k + 1)) r
      · obtain ⟨r, hr, hp⟩ := hp; rw [hp] at hside ⊢; rw [side_port hL3 hq hr hside]
      · rw [(IH i hi j hj t ht).dead (a, b) q hq ha hb hside (fun r hr h => hp ⟨r, hr, h⟩) (by omega)] at hz
        cases hz
    rcases mem_terms.1 (ominL_mem hx) with ⟨hs, hj0, hψ⟩ | ⟨q', hq', hψ⟩
    · simp only at hj0; subst hj0
      have hb0 : b ≠ 0 := by
        intro hb0; subst hb0
        match q, hq, hnb, hside, hrow with
        | 0, _, hnb, _, hrow | 2, _, hnb, _, hrow =>
          simp only [nb] at hnb; split at hnb <;> cases hnb; exact hsv ⟨hs, by simp [lift, ← hrow rfl]⟩
        | 1, _, _, hside, _ => simp only [onSide] at hside; omega
        | 3, _, hnb, _, _ => simp [nb] at hnb
      have hp := isport 4 (by omega) (.inr hb0) x hψ
      refine ⟨hp, ?_⟩
      have hm := (IH i hi 0 hj 4 (by omega)).mat q hq; rw [← hp, hψ] at hm
      exact ole_some (hm ▸ hc.2.1 hs i hi q hq)
    · obtain ⟨z, w, hz, hw, rfl⟩ := oadd_eq.1 hψ
      have hp := isport q' (by omega) (.inl hq') w hw
      refine ⟨hp, ?_⟩
      have hm := (IH i hi j hj q' (by omega)).mat q hq; rw [← hp, hw] at hm
      have := hc.2.2.1 i hi j hj q' hq' q hq; rw [hz, ← hm] at this
      exact ole_some this
  obtain ⟨hp, y, hy, hle⟩ := key
  have hq2 : opp q < 4 := by unfold opp; omega
  have hp' := port_opp hq hp hside' hrow hcol
  rw [hp] at hu; rw [hp'] at hv ⊢
  obtain ⟨y', hy', hle'⟩ := r2B_spec rs n (ls k) (ls (k + 1)) X s (hc.2.2.2.1 i hi j hj q hq) hnb
    (by rw [IP i hi j hj q hq]; exact hu) (by rw [IP i' hi' j' hj' _ hq2]; exact hv) hy
  have h0 := (IH i' hi' j' hj' (opp q) (by omega)).src0 _ (by simp [Start, hq2]) hv
  obtain ⟨c, hc', hle''⟩ := ominL_le (a := y' + 0) (mem_terms.2 (.inr ⟨opp q, hq2, by rw [hy', h0]; rfl⟩))
  exact ⟨c, hc', by omega⟩

omit hs5 IP in
theorem st_dead : ∀ e q, q < 4 → e.1 < n ^ (k + 1 + 1) → e.2 < n ^ (k + 1 + 1) → onSide (n ^ (k + 1 + 1)) q e →
    (∀ r < 4, e ≠ port (n ^ (k + 1 + 1)) r) → ¬(s = 4 ∧ e.2 = 0) → psi rs n ls (k + 1) X s e = none := by
  have hL3 := big_pow h3 k
  have e2 : n ^ (k + 1 + 1) = n ^ (k + 1) * n := Nat.pow_succ _ _
  intro e q hq h1 h2 hside hp hs
  rw [e2] at h1 h2 hside hp
  obtain ⟨i, j, a, b, hi, hj, ha, hb, rfl⟩ := decomp (L := n ^ (k + 1)) (n := n) (by omega) e h1 h2
  obtain ⟨hs1, hs2⟩ := side_lift (by omega) hi hj ha hb hq hside
  rw [psi_lift _ _ ha hb]
  by_cases hport : (a, b) = port (n ^ (k + 1)) q
  · rw [hport, terms_port IH hi hj hq]
    refine hc.2.2.2.2.2.1 i hi j hj q hq ?_
    have hne : (i, j) ≠ port n q := fun h => hp q hq (by rw [hport, port_big hn (odd_pow hn _) hq, ← h])
    simp only [sideB, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, Bool.not_eq_true',
      Bool.and_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨hs1, hne⟩, ?_⟩
    by_cases hq3 : q = 3
    · subst hq3; simp only [onSide] at hs1; simp only [port, Prod.mk.injEq] at hport
      left; intro h4; exact hs ⟨h4, by simp [lift, hs1, hport.2]⟩
    · exact .inr hq3
  · have hnp : ∀ r < 4, (a, b) ≠ port (n ^ (k + 1)) r := fun r hr h => by
      have := side_port hL3 hq hr (h ▸ hs2); subst this; exact hport h
    cases h : ominL (terms rs n ls k X s (i, j) (a, b)) with
    | none => rfl
    | some c =>
      rcases mem_terms.1 (ominL_mem h) with ⟨hs4, hj0, hψ⟩ | ⟨q', hq', hψ⟩
      · simp only at hj0; subst hj0
        rw [(IH i hi 0 hj 4 (by omega)).dead (a, b) q hq ha hb hs2 hnp
          (fun h' => hs ⟨hs4, by simp [lift, h'.2]⟩)] at hψ
        cases hψ
      · obtain ⟨z, w, -, hw, -⟩ := oadd_eq.1 hψ
        rw [(IH i hi j hj q' (by omega)).dead (a, b) q hq ha hb hs2 hnp (by omega)] at hw
        cases hw

omit hs5 IP in
theorem st_mat : ∀ q < 4, psi rs n ls (k + 1) X s (port (n ^ (k + 1 + 1)) q) = (ls (k + 1)).m X s q := by
  have hL1 : 1 ≤ n ^ (k + 1) := by have := big_pow h3 k; omega
  intro q hq
  have hpn := port_lt (L := n) (q := q) (by omega); have hpL := port_lt (L := n ^ (k + 1)) (q := q) hL1
  rw [Nat.pow_succ n (k + 1), port_big hn (odd_pow hn _) hq, psi_lift _ _ hpL.1 hpL.2, terms_port IH hpn.1 hpn.2 hq,
    hc.2.2.2.2.2.2 q hq]

theorem step_good : Good (ok rs n (k + 1) X) (n ^ (k + 1 + 1)) s (psi rs n ls (k + 1) X s) ((ls (k + 1)).m X s) :=
  ⟨st_lip hn h3 hs5 IH IP hc, st_real hn h3 hs5 IH IP hc, st_src0 hn h3 hs5 IH hc,
    st_dead hn h3 IH hc, st_mat hn h3 IH hc⟩
end StepProof

/-! ## Computing the doorway tables -/

def names (rs : HashMap Char Room) : List Char := rs.keys

/-- Shortest distances on a small weighted graph (only ever checked, never trusted). -/
def spfa (V : Nat) (adj : Array (List (Nat × Nat))) (init : List (Nat × Nat)) : Array (Option Nat) := Id.run do
  let mut d : Array (Option Nat) := Array.replicate V none
  let mut q : Array Nat := #[]
  for (v, x) in init do
    if (d[v]?.join).all (x < ·) then
      d := d.set! v (some x); q := q.push v
  let mut i := 0
  for _ in [0:V * V] do
    if h : i < q.size then
      let u := q[i]; i := i + 1
      if let some du := d[u]?.join then
        for (v, w) in adj[u]?.getD [] do
          if (d[v]?.join).all (du + w < ·) then
            d := d.set! v (some (du + w)); q := q.push v
    else break
  return d

def lvl0 (rs : HashMap Char Room) (n : Nat) : Lvl :=
  (names rs).foldl (fun l X =>
    let l := (List.range 4).foldl (fun l q => { l with po := l.po.insert (X, q) (ok rs n 0 X (port n q)) }) l
    (List.range 5).foldl (fun l s =>
      let d := dist0 rs n X s
      (List.range 4).foldl (fun l q => match d[port n q]? with
        | some x => { l with M := l.M.insert (X, s, q) x }
        | none => l) l) l) {}

def up (rs : HashMap Char Room) (n : Nat) (prev : Lvl) : Lvl :=
  (names rs).foldl (fun l X =>
    let tm : Array Char := (Array.range (n * n)).map fun c => tmplAt rs X (c / n) (c % n)
    let A := fun i j => tm.getD (i * n + j) ' '
    let adj : Array (List (Nat × Nat)) := (Array.range (n * n * 4)).map fun u =>
      let q := u % 4; let c := u / 4; let i := c / n; let j := c % n
      ((List.range 4).filterMap fun r => if r = q then none else (prev.m (A i j) q r).map fun w => (c * 4 + r, w)) ++
      (match nb n (i, j) q with
        | some (i', j') => if prev.p (A i j) q && prev.p (A i' j') (opp q) then [((i' * n + j') * 4 + opp q, 1)] else []
        | none => [])
    let l := (List.range 4).foldl (fun l q =>
      { l with po := l.po.insert (X, q) (prev.p (A (port n q).1 (port n q).2) q) }) l
    (List.range 5).foldl (fun l s =>
      let init := if s < 4 then [(((port n s).1 * n + (port n s).2) * 4 + s, 0)] else
        (List.range n).flatMap fun i => (List.range 4).filterMap fun q => (prev.m (A i 0) 4 q).map fun x => (i * n * 4 + q, x)
      let l := { l with B := l.B.insert (X, s) (spfa (n * n * 4) adj init) }
      (List.range 4).foldl (fun l q => match val rs n prev l X s (port n q) q with
        | some x => { l with M := l.M.insert (X, s, q) x }
        | none => l) l) l) {}

def levels (rs : HashMap Char Room) (n K : Nat) : Array Lvl :=
  (List.range K).foldl (fun acc _ => acc.push (up rs n acc.back!)) #[lvl0 rs n]

/-- Everything the fast path needs, all checked at run time. -/
def Fast (rs : HashMap Char Room) (n : Nat) (ls : Nat → Lvl) (K : Nat) : Prop :=
  n % 2 = 1 ∧ 3 ≤ n ∧ 'T' ∈ names rs ∧
  (∀ X ∈ names rs, ∀ i < n, ∀ j < n, tmplAt rs X i j ∈ names rs) ∧
  (∀ X ∈ names rs, (∀ s < 5, Check0 n (dist0 rs n X s) ((ls 0).m X s) s) ∧
    ∀ q < 4, (ls 0).p X q = ok rs n 0 X (port n q)) ∧
  ∀ k < K, ∀ X ∈ names rs, (∀ s < 5, StepOK rs n (ls k) (ls (k + 1)) X s) ∧
    ∀ q < 4, (ls (k + 1)).p X q = (ls k).p (tmplAt rs X (port n q).1 (port n q).2) q

instance (rs n ls K) : Decidable (Fast rs n ls K) := by
  unfold Fast; repeat' apply instDecidableAnd
  all_goals infer_instance

theorem good_all {rs : HashMap Char Room} {n ls K} (h : Fast rs n ls K) : ∀ k ≤ K, ∀ X ∈ names rs,
    (∀ s < 5, Good (ok rs n k X) (n ^ (k + 1)) s (psi rs n ls k X s) ((ls k).m X s)) ∧
    ∀ q < 4, (ls k).p X q = ok rs n k X (port (n ^ (k + 1)) q) := by
  obtain ⟨hn, h3, -, hT, h0, hK⟩ := h
  intro k; induction k with
  | zero => intro _ X hX; exact ⟨fun s hs => good0 ((h0 X hX).1 s hs), by simpa using (h0 X hX).2⟩
  | succ k ih =>
    intro hk X hX
    have IH := fun i hi j hj => ih (by omega) _ (hT X hX i hi j hj)
    obtain ⟨hS, hP⟩ := hK k (by omega) X hX
    refine ⟨fun s hs => step_good hn h3 hs (fun i hi j hj t ht => (IH i hi j hj).1 t ht)
      (fun i hi j hj => (IH i hi j hj).2) (hS s hs), fun q hq => ?_⟩
    have hL1 : 1 ≤ n ^ (k + 1) := by have := big_pow h3 k; omega
    have hpn := port_lt (L := n) (q := q) (by omega); have hpL := port_lt (L := n ^ (k + 1)) (q := q) hL1
    rw [hP q hq, (IH _ hpn.1 _ hpn.2).2 q hq, Nat.pow_succ n (k + 1), port_big hn (odd_pow hn _) hq,
      ok_lift hpn.1 hpn.2 hpL.1 hpL.2]

/-! ## The answer -/

/-- From an exact distance label from the west side, and the least label on the east side. -/
def answerOf {ok : Nat × Nat → Bool} {L : Nat} (ψ : Nat × Nat → Option Nat) (hlip : Lip ok ψ)
    (h0 : ∀ a, a.2 = 0 → ok a → ψ a = some 0)
    (hreal : ∀ t y, t.2 + 1 = L → t.1 < L → ψ t = some y → ∃ a, a.2 = 0 ∧ ok a ∧ Walk ok a t y)
    (ans : Option Nat) (h1 : ∀ m, ans = some m → ∃ t, t.2 + 1 = L ∧ t.1 < L ∧ ψ t = some m)
    (h2 : ∀ t y, t.2 + 1 = L → ok t → ψ t = some y → ∃ m, ans = some m ∧ m ≤ y) :
    PSum {m // Fewest ok L m} (∀ m, ¬ Fewest ok L m) :=
  match ans with
  | some m => .inl ⟨m, by
      obtain ⟨t, ht, ht1, hψ⟩ := h1 m rfl; obtain ⟨a, ha, hoka, w⟩ := hreal t m ht ht1 hψ
      refine ⟨⟨a, t, ha, ht, hoka, w.ok_end hoka, w⟩, fun s t m' hs ht hoks hokt w => ?_⟩
      obtain ⟨y, hy, hle⟩ := hlip.walk w (h0 s hs hoks); obtain ⟨m'', hm, hle'⟩ := h2 t y ht hokt hy
      cases hm; omega⟩
  | none => .inr fun _ ⟨⟨a, t, ha, ht, hoka, hokt, w⟩, _⟩ => by
      obtain ⟨y, hy, -⟩ := hlip.walk w (h0 a ha hoka); obtain ⟨m, hm, -⟩ := h2 t y ht hokt hy
      cases hm

def westSeeds (ok : Nat × Nat → Bool) (L : Nat) : List (Nat × Nat) :=
  (List.range L).filterMap fun r => if ok (r, 0) then some (r, 0) else none

/-- The fallback: one breadth-first search over the whole map. -/
def slow (rs : HashMap Char Room) (n k : Nat) :
    PSum {m // Fewest (ok rs n k 'T') (n ^ (k + 1)) m} (∀ m, ¬ Fewest (ok rs n k 'T') (n ^ (k + 1)) m) :=
  let ok' := ok rs n k 'T'
  let L := n ^ (k + 1)
  let d := bfs ok' L (fun _ h => ok_range h) (westSeeds ok' L)
  have spec := bfs_spec ok' L (fun _ h => ok_range h) (westSeeds ok' L)
  have mem : ∀ a, a ∈ westSeeds ok' L ↔ a.2 = 0 ∧ a.1 < L ∧ ok' a = true := fun a => by
    simp only [westSeeds, List.mem_filterMap, List.mem_range]; constructor
    · rintro ⟨r, hr, h⟩; split at h <;> cases h; exact ⟨rfl, hr, by assumption⟩
    · rintro ⟨h1, h2, h3⟩; exact ⟨a.1, h2, by rw [show (a.1, 0) = a from Prod.ext rfl h1.symm] at *; simp [h3]⟩
  answerOf (d[·]?) spec.2.1 (fun a ha hok => spec.1 a ((mem a).2 ⟨ha, (ok_range hok).1, hok⟩))
    (fun t y _ _ h => by obtain ⟨a, ha, w⟩ := spec.2.2 t y h; exact ⟨a, ((mem a).1 ha).1, ((mem a).1 ha).2.2, w⟩)
    (ominL ((List.range L).map fun r => d[(r, L - 1)]?))
    (fun m h => by
      obtain ⟨r, hr, h⟩ := List.mem_map.1 (ominL_mem h); rw [List.mem_range] at hr
      exact ⟨(r, L - 1), by simp; omega, hr, h⟩)
    (fun t y ht hok h => ominL_le (List.mem_map.2 ⟨t.1, List.mem_range.2 (ok_range hok).1,
      by rw [show (t.1, L - 1) = t from Prod.ext rfl (by omega)]; exact h⟩))

def solveN (rs : HashMap Char Room) (n k : Nat) :
    PSum {m // Fewest (ok rs n k 'T') (n ^ (k + 1)) m} (∀ m, ¬ Fewest (ok rs n k 'T') (n ^ (k + 1)) m) :=
  let lv := levels rs n k
  let ls := fun j => lv[j]!
  if h : Fast rs n ls k then
    have hg := ((good_all h k (Nat.le_refl _) 'T' h.2.2.1).1 4 (by omega))
    have hL3 := big_pow h.2.1 k
    answerOf (psi rs n ls k 'T' 4) hg.lip
      (fun a ha hok => hg.src0 a (by simp only [Start, Nat.lt_irrefl, ↓reduceIte]; exact ⟨ha, (ok_range hok).1, hok⟩) hok)
      (fun t y _ ht1 h => by
        obtain ⟨a, ha, w⟩ := hg.real t y ht1 (by omega) h
        simp only [Start, Nat.lt_irrefl, ↓reduceIte] at ha; exact ⟨a, ha.1, ha.2.2, w⟩)
      ((ls k).m 'T' 4 1)
      (fun _ h => ⟨port (n ^ (k + 1)) 1, by simp [port]; omega, by simp [port]; omega, by rw [hg.mat 1 (by omega), h]⟩)
      (fun t y ht hok h => by
        have b := ok_range hok
        by_cases hp : ∃ r < 4, t = port (n ^ (k + 1)) r
        · obtain ⟨r, hr, rfl⟩ := hp
          have := side_port hL3 (by omega : 1 < 4) hr (by simp only [onSide]; exact ht); subst this
          rw [hg.mat 1 (by omega)] at h; exact ⟨y, h, Nat.le_refl _⟩
        · rw [hg.dead t 1 (by omega) b.1 b.2 (by simp only [onSide]; exact ht) (fun r hr e => hp ⟨r, hr, e⟩)
            (by omega)] at h
          cases h)
  else slow rs n k

/-- Fewest steps across the workshop after `k - 1` recursive expansions (the puzzle has `k = 9`). -/
def solve (rs : HashMap Char Room) (k : Nat) :
    PSum {m // Fewest (ok rs (size rs) k 'T') (size rs ^ (k + 1)) m}
      (∀ m, ¬ Fewest (ok rs (size rs) k 'T') (size rs ^ (k + 1)) m) := solveN rs (size rs) k

def show' {P : Nat → Prop} {β} : PSum {m // P m} β → String
  | .inl ⟨m, _⟩ => toString m
  | .inr _ => "none"

def ex := "Room \"T\":\n\n92tt9\n2929t\nTTt2T\nttt29\n99t9t\n\n##.##\n##..#\n..#..\n#...#\n##.##\n\n\nRoom \"t\":\n\nt9tt9\n9t2tt\nt9t9t\ntt22t\n9tt29\n\n##.##\n##..#\n..#..\n#..##\n##.##\n\n\nRoom \"9\":\n\n92229\nttt9t\nt2ttt\nt9t29\n9tt9t\n\n##.##\n###.#\n..#..\n#.###\n##.##\n\n\nRoom \"2\":\n\n92299\n222t2\n222t2\n9t222\n29229\n\n##.##\n#..##\n..#..\n##..#\n##.##"
#guard show' (solve (parse ex) 1) == "40"
#guard show' (solve (parse ex) 2) == "222"

def main : IO Unit := do
  let rs := parse (← IO.FS.readFile "day12/12.txt")
  IO.println s!"{show' (solve rs 9)} -"
