import Std.Data.HashMap
import Std.Data.HashSet
import Aoc
open Aoc

/-! Day 9: damaged traces on a grid. Part 1: total print time of the traces that can be deduced.
Part 2: of the full repair into one closed loop.
Spec: `arms`, `Allowed`, `Excl`, `Known`, `value`, `Total`, `Reach`, `Valid`, `Repair`, and the types of
`solve`, `solve2`. -/

def shapes : List Char := ['|', '-', 'F', '7', 'L', 'J']
def dirs : List (Int × Int) := [(-1, 0), (1, 0), (0, -1), (0, 1)]

/-- The directions (row, column) a trace connects to. -/
def arms : Char → List (Int × Int)
  | '|' => [(-1, 0), (1, 0)] | '-' => [(0, -1), (0, 1)] | 'F' => [(1, 0), (0, 1)]
  | '7' => [(1, 0), (0, -1)] | 'L' => [(-1, 0), (0, 1)] | 'J' => [(-1, 0), (0, -1)] | _ => []

def cost : Char → Nat
  | '|' => 2 | '-' => 3 | 'F' => 5 | '7' => 7 | 'L' => 11 | 'J' => 13 | _ => 0

def mv (p d : Int × Int) : Int × Int := (p.1 + d.1, p.2 + d.2)
def neg (d : Int × Int) : Int × Int := (-d.1, -d.2)

/-- On the board and not an obstruction. -/
def isOpen (g : Grid) (p : Int × Int) : Bool := (g.getI? p).any (· != '#')

/-- `s` is a trace that fits what the sketch shows at `p` (damaged, or exactly `s`). -/
def Allowed (g : Grid) (p : Int × Int) (s : Char) : Prop :=
  s ∈ shapes ∧ (g.getI? p = some '.' ∨ g.getI? p = some s)

/-- Shape `s` is ruled out at `p`: it connects towards an edge or obstruction, or towards a tile
whose every shape left (that it could still be) disagrees about that connection. -/
inductive Excl (g : Grid) : Int × Int → Char → Prop
  | wall {p s d} : d ∈ dirs → d ∈ arms s → isOpen g (mv p d) = false → Excl g p s
  | nbr {p s d} : d ∈ dirs → isOpen g (mv p d) = true →
      (∀ t, Allowed g (mv p d) t → (neg d ∈ arms t ↔ d ∈ arms s) → Excl g (mv p d) t) → Excl g p s

/-- The shape at `p` is deduced to be `s`: every other shape is ruled out, and `s` is not. -/
def Known (g : Grid) (p : Int × Int) (s : Char) : Prop :=
  Allowed g p s ∧ ¬ Excl g p s ∧ ∀ t, Allowed g p t → t ≠ s → Excl g p t

/-- The open tiles. -/
abbrev cells (g : Grid) := g.cells (· != '#')

/-- Print time with `f` giving the deduced shapes: base time × (1 + row + 1000 × column). -/
def value (g : Grid) (f : Int × Int → Option Char) : Nat :=
  ((cells g).map fun p => match f p with
    | some s => cost s * (1 + p.1.toNat + 1000 * p.2.toNat) | none => 0).sum

def Total (g : Grid) (v : Nat) : Prop :=
  ∃ f, (∀ p ∈ cells g, ∀ s, f p = some s ↔ Known g p s) ∧ v = value g f

theorem Total.unique {g v w} (h : Total g v) (h' : Total g w) : v = w := by
  obtain ⟨f, hf, rfl⟩ := h; obtain ⟨f', hf', rfl⟩ := h'
  exact congrArg List.sum (List.map_congr_left fun p hp => by rw [Option.ext fun s => (hf p hp s).trans (hf' p hp s).symm])

/-- Following connections of `f` from `p` reaches `q`. -/
inductive Reach (f : Int × Int → Char) : Int × Int → Int × Int → Prop
  | refl p : Reach f p p
  | step {p q d} : d ∈ arms (f p) → Reach f (mv p d) q → Reach f p q

/-- A full repair `f`: every open tile gets a trace fitting the sketch, neighbours agree on every
connection (none points off the board or into an obstruction), and all are connected. As every
trace has two ends, that is one closed loop. -/
def Valid (g : Grid) (f : Int × Int → Char) : Prop :=
  (∀ p ∈ cells g, Allowed g p (f p) ∧
    ∀ d ∈ dirs, (d ∈ arms (f p) ↔ isOpen g (mv p d) = true ∧ neg d ∈ arms (f (mv p d)))) ∧
  ∀ p ∈ cells g, ∀ q ∈ cells g, Reach f p q

/-- The board can be repaired, and every repair takes `v` to print. -/
def Repair (g : Grid) (v : Nat) : Prop := (∃ f, Valid g f) ∧ ∀ f, Valid g f → value g (some ∘ f) = v

theorem Repair.unique {g v w} (h : Repair g v) (h' : Repair g w) : v = w := by
  obtain ⟨⟨f, hf⟩, hv⟩ := h; rw [← hv f hf, h'.2 f hf]

/-! Shape lists per tile (the shapes not yet ruled out), narrowed by a worklist. -/

abbrev Pos := Int × Int
abbrev St := Std.HashMap Pos (List Char)

def dom0 (g : Grid) (p : Pos) : List Char := ((g.getI? p).map fun c => shapes.filter fun s => c == '.' || c == s).getD []

def look (g : Grid) (st : St) (p : Pos) : List Char := st.getD p (dom0 g p)

theorem look_ins (g st p x q) : look g (st.insert p x) q = if p = q then x else look g st q := by simp [look, Std.HashMap.getD_insert]

theorem allowed_dom0 {g p s} : s ∈ dom0 g p ↔ Allowed g p s := by unfold dom0 Allowed; cases g.getI? p <;> simp

theorem cell_iff {g p} : p ∈ cells g ↔ isOpen g p = true := Grid.mem_cells ..

theorem cell_of_allowed {g p s} (h : Allowed g p s) : p ∈ cells g := by simp [Allowed, cell_iff, isOpen, shapes] at *; grind

/-- Each neighbour still has a shape agreeing with `s` (or is a wall and `s` doesn't point there). -/
def ok (g : Grid) (st : St) (p : Pos) (s : Char) : Bool := dirs.all fun d =>
  if isOpen g (mv p d) then (look g st (mv p d)).any fun t => decide (neg d ∈ arms t) == decide (d ∈ arms s)
  else !decide (d ∈ arms s)

def I (g : Grid) (st : St) : Prop := ∀ p, ∀ s ∈ look g st p, Allowed g p s

theorem I_ins {g st p x} (hI : I g st) (h : ∀ s ∈ x, s ∈ look g st p) : I g (st.insert p x) := fun r s hs => by grind [I, look_ins]

theorem mv_back {p d} (hd : d ∈ dirs) : neg d ∈ dirs ∧ mv (mv p d) (neg d) = p := by simp [dirs, mv, neg] at *; grind
theorem arms_dirs {s d} (h : d ∈ arms s) : d ∈ dirs := by unfold arms at h; split at h <;> simp [dirs] at * <;> grind

/-- Changing tile `p` doesn't change `ok` anywhere except next to `p`. -/
theorem ok_ins {g st p x r s} (hr : r ∉ dirs.map (mv p)) : ok g (st.insert p x) r s = ok g st r s := by
  unfold ok; rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]; simp only [List.mem_map, look_ins] at hr ⊢; grind [mv_back]

def size (g : Grid) (st : St) : Nat := ((cells g).map fun p => (look g st p).length).sum

theorem sum_le {α} (l : List α) (f g : α → Nat) (h : ∀ x ∈ l, f x ≤ g x) :
    (l.map f).sum ≤ (l.map g).sum ∧ ((∃ x ∈ l, f x < g x) → (l.map f).sum < (l.map g).sum) := by induction l <;> simp_all <;> grind

theorem size_lt {g st p x} (hp : p ∈ cells g) (h : x.length < (look g st p).length) : size g (st.insert p x) < size g st :=
  (sum_le _ _ _ fun q _ => by rw [look_ins]; split <;> simp_all; omega).2 ⟨p, hp, by simp [look_ins, h]⟩

def Closed (g : Grid) (st : St) : Prop := ∀ p ∈ cells g, ∀ s ∈ look g st p, ok g st p s = true

/-! Part 1: what the worklist leaves is exactly what `Excl` doesn't rule out. -/

def Good (g : Grid) (st : St) : Prop := ∀ p s, Allowed g p s → s ∉ look g st p → Excl g p s

theorem good_step {g st} (h : Good g st) (p) : Good g (st.insert p ((look g st p).filter (ok g st p))) := by
  intro r s hs hn; by_cases hm : s ∈ look g st r; rotate_left; exact h r s hs hm
  rw [look_ins] at hn; split at hn; rotate_left; exact absurd hm hn
  subst_vars; obtain ⟨d, hd, hf⟩ := List.all_eq_false.1 (show ok g st r s = false by simpa [hm] using hn)
  split at hf; exact .nbr hd ‹_› fun t ht ha => h _ t ht fun tm => by grind
  exact .wall hd (by simpa using hf) (by simp_all)

theorem complete {g st} (hI : I g st) (cl : Closed g st) {p s} (h : Excl g p s) : s ∉ look g st p := by
  induction h with | @wall p s d hd | @nbr p s d hd =>
    intro hs; have := List.all_eq_true.1 (cl p (cell_of_allowed (hI _ _ hs)) s hs) d hd; grind [I, List.any_eq_true]

/-- Valid repairs fit the shape lists. -/
def Fits (g : Grid) (st : St) (f : Pos → Char) : Prop := ∀ p ∈ cells g, f p ∈ look g st p

theorem fits_step {g f st} (hv : Valid g f) (h : Fits g st f) (p) : Fits g (st.insert p ((look g st p).filter (ok g st p))) f := fun r hr => by
    rw [look_ins]; split; rotate_left; exact h r hr
    subst_vars; refine List.mem_filter.2 ⟨h _ hr, List.all_eq_true.2 fun d hd => ?_⟩; have := (hv.1 r hr).2 d hd; split <;> grind [cell_iff, Fits]

/-- Narrow tiles from the worklist `q` until every tile is `ok`. Shrinks the lists, keeps every fitting repair
and `Good`. Also returns the changed tiles. -/
def prop (g : Grid) (st : St) (q ch : List Pos) (hI : I g st) (hc : ∀ p ∈ cells g, p ∉ q → ∀ s ∈ look g st p, ok g st p s) :
    {r : St × List Pos // I g r.1 ∧ Closed g r.1 ∧ size g r.1 ≤ size g st ∧ (∀ f, Valid g f → Fits g st f → Fits g r.1 f) ∧
      (Good g st → Good g r.1)} :=
  match q with
  | [] => ⟨(st, ch), hI, fun p hp => hc p hp (by simp), Nat.le_refl _, fun _ _ h => h, id⟩
  | p :: q =>
    if hx : ((look g st p).filter (ok g st p)).length < (look g st p).length then
      let ⟨r, h1, h2, h3, h4, h5⟩ := prop g (st.insert p ((look g st p).filter (ok g st p))) (dirs.map (mv p) ++ q) (p :: ch)
        (I_ins hI fun _ h => (List.mem_filter.1 h).1) fun r hr hq s hs => by
          simp only [List.mem_append, not_or] at hq; rw [ok_ins hq.1]; rw [look_ins] at hs; split at hs <;> grind
      ⟨r, h1, h2, Nat.le_trans h3 (sum_le _ _ _ fun q _ => by rw [look_ins]; split <;> simp_all [List.length_filter_le]).1,
        fun f hv hf => h4 f hv (fits_step hv hf p), fun h => h5 (good_step h p)⟩
    else prop g st q ch hI fun r hr hq s hs => by by_cases e : r = p; subst e; all_goals grind [List.length_filter_eq_length_iff]
termination_by (size g st, q.length)
decreasing_by
  · obtain ⟨s, hs, -⟩ := List.length_filter_lt_length_iff_exists.1 hx; exact Prod.Lex.left _ _ (size_lt (cell_of_allowed (hI _ _ hs)) hx)
  · exact Prod.Lex.right _ (by simp)

/-- The worklist run from the sketch, with the facts both parts need. -/
def root (g : Grid) : {st : St // I g st ∧ Good g st ∧ (∀ f, Valid g f → Fits g st f) ∧ Closed g st} :=
  let ⟨(st, _), hI, hc, _, hF, hG⟩ := prop g ∅ (cells g) [] (fun p s h => allowed_dom0.1 (by simpa [look] using h)) (fun p hp hq => absurd hp hq)
  ⟨st, hI, hG fun p s hs hn => absurd (allowed_dom0.2 hs) (by simpa [look] using hn),
    fun f hv => hF f hv fun p hp => by simpa [look] using allowed_dom0.2 (hv.1 p hp).1, hc⟩

def solve (g : Grid) : {v // Total g v} :=
  let ⟨st, hI, hG, _, cl⟩ := root g
  let f := fun p => (look g st p).head?.filter fun s => (look g st p).all (· == s)
  ⟨value g f, f, fun p _ s => by
    have := @complete _ _ hI cl p; unfold Known Good I at *; cases h : look g st p <;> simp_all [f] <;> grind, rfl⟩

/-! Part 2. A walk along tiles with one shape left finds the loop through them; if it closes before
covering every tile, no repair fits (`covers`). -/

def one (g : Grid) (st : St) (p : Pos) : Char := (look g st p).headD ' '
abbrev Single (g : Grid) (st : St) (p : Pos) : Prop := look g st p = [one g st p]

theorem Reach.trans {f p q r} (h : Reach f p q) (h' : Reach f q r) : Reach f p r := by induction h <;> grind [Reach.step]

/-- What the walk has seen (`S`) and still has to visit (`stk`). -/
def CInv (g : Grid) (st : St) (p0 : Pos) (stk : List Pos) (S : Std.HashSet Pos) : Prop :=
  (∀ x, x ∈ S ∨ x ∈ stk → x ∈ cells g ∧ Reach (one g st) p0 x) ∧ (p0 ∈ S ∨ p0 ∈ stk) ∧
  ∀ x ∈ S, Single g st x ∧ ∀ d ∈ arms (one g st x), mv x d ∈ S ∨ mv x d ∈ stk

theorem start {g st p0} (hp : p0 ∈ cells g) : CInv g st p0 [p0] ∅ := ⟨by simp [hp, Reach.refl], by simp, by simp⟩

/-- Depth-first walk from `p0` along tiles with one shape left; stops at a tile with more. -/
def comp (g : Grid) (st : St) (hc : Closed g st) (p0 : Pos) (stk : List Pos) (S : Std.HashSet Pos)
    (h : CInv g st p0 stk S) : PSum {S // CInv g st p0 [] S} {x // x ∈ cells g ∧ ¬ Single g st x} :=
  match stk with
  | [] => .inl ⟨S, h⟩
  | x :: stk =>
    if hx : x ∈ S then comp g st hc p0 stk S (by grind [CInv])
    else if hs : Single g st x then
      comp g st hc p0 ((arms (one g st x)).map (mv x) ++ stk) (S.insert x) (by
        have := List.all_eq_true.1 (hc x (h.1 x (by simp)).1 (one g st x) (by rw [hs]; simp))
        simp only [CInv, Std.HashSet.mem_insert, beq_iff_eq, List.mem_append, List.mem_map, List.mem_cons] at h ⊢
        grind [Reach.step, Reach.refl, Reach.trans, arms_dirs, cell_iff])
    else .inr ⟨x, (h.1 x (by simp)).1, hs⟩
termination_by (((cells g).map fun y => if y ∈ S then 0 else 1).sum, stk.length)
decreasing_by
  · exact Prod.Lex.right _ (by simp)
  · exact Prod.Lex.left _ _ ((sum_le _ _ _ fun y _ => by simp [Std.HashSet.mem_insert]; grind).2 ⟨x, (h.1 x (by simp)).1, by simp [hx]⟩)

/-- A closed walk covers every tile, if any repair fits. -/
theorem covers {g st p0 S f} (h : CInv g st p0 [] S) (hv : Valid g f) (hf : Fits g st f) : ∀ x ∈ cells g, x ∈ S := by
  have : ∀ x y, Reach f x y → x ∈ S → y ∈ S := fun x y hr => by induction hr <;> grind [Fits, CInv]
  exact fun y hy => this _ _ (hv.2 p0 (by grind [CInv]) y hy) (by grind [CInv])

/-- The print times of some valid repairs, including every one that fits `st`. -/
abbrev Res (g st) := {L : List Nat // (∀ v ∈ L, ∃ f, Valid g f ∧ value g (some ∘ f) = v) ∧ ∀ f, Valid g f → Fits g st f → value g (some ∘ f) ∈ L}

/-- Walks from each changed tile in `ch` (a loop closing early shows no repair fits), then branches on the
first tile not down to one shape. -/
def search (g : Grid) (C : List Pos) (hC : C = cells g) (st : St) (hI : I g st) (hc : Closed g st) (ch : List Pos) : Res g st :=
  match ch with
  | x :: xs =>
    if hs : Single g st x then
      match comp g st hc x [x] ∅ (start (cell_of_allowed (hI x (one g st x) (by rw [hs]; simp)))) with
      | .inl ⟨S, hS⟩ =>
        if hall : ∀ y ∈ C, y ∈ S then search g C hC st hI hc xs else ⟨[], by simp, fun f _ _ => (hall (hC ▸ covers hS ‹_› ‹_›)).elim⟩
      | .inr _ => search g C hC st hI hc xs
    else search g C hC st hI hc xs
  | [] =>
  match hp : C.find? fun p => (look g st p).length != 1 with
  | some p =>
    have hpc : p ∈ cells g := hC ▸ List.mem_of_find?_eq_some hp
    let child (s : {s // s ∈ look g st p}) : Res g (st.insert p [s.1]) :=
      let ⟨(st', ch'), hI', hc', hP, hF, _⟩ := prop g (st.insert p [s.1]) (dirs.map (mv p)) [p] (I_ins hI (by simp [s.2]))
        (fun r hr hq t ht => by rw [ok_ins hq]; rw [look_ins] at ht; split at ht <;> grind [Closed])
      have : size g st' < size g st := Nat.lt_of_le_of_lt hP (size_lt hpc (by
        have := List.length_pos_of_mem s.2; have := List.find?_some hp; simp_all; omega))
      let ⟨L, h1, h2⟩ := search g C hC st' hI' hc' ch'; ⟨L, h1, fun f hv hf => h2 f hv (hF f hv hf)⟩
    ⟨(look g st p).attach.flatMap fun s => (child s).1, fun v hv => by
      obtain ⟨s, -, hs⟩ := List.mem_flatMap.1 hv; exact (child s).2.1 v hs, fun f hv hf => List.mem_flatMap.2 ⟨_, List.mem_attach _ _,
      (child ⟨f p, hf p hpc⟩).2.2 f hv fun r hr => by rw [look_ins]; split <;> simp_all [hf r hr]⟩⟩
  | none =>
    if h0 : cells g = [] then ⟨[0], by simp_all [Valid, value], by simp_all [value]⟩ else
    match comp g st hc _ [_] ∅ (start (List.head_mem h0)) with
    | .inr ⟨x, hx, hn⟩ => absurd (List.find?_eq_none.1 hp x (hC ▸ hx)) (by simp [List.length_eq_one_iff]; grind [one])
    | .inl ⟨S, hS⟩ =>
      if hall : ∀ x ∈ cells g, x ∈ S then
        have hsing : ∀ q ∈ cells g, Single g st q := fun q hq => (hS.2.2 q (hall q hq)).1
        have loc : ∀ p ∈ cells g, ∀ d ∈ dirs, (d ∈ arms (one g st p) ↔ isOpen g (mv p d) ∧ neg d ∈ arms (one g st (mv p d))) :=
          fun p hp d hd => by
            have h := List.all_eq_true.1 (hc p hp (one g st p) (by simp [hsing p hp])) d hd; have := hsing (mv p d); split at h <;> grind [cell_iff]
        have back : ∀ x y, x ∈ cells g → Reach (one g st) x y → Reach (one g st) y x := fun x y hx hr => by
          induction hr <;> grind [mv_back, arms_dirs, cell_iff, Reach.trans, Reach.step, Reach.refl]
        ⟨[value g (some ∘ one g st)], fun v hv => ⟨one g st, ⟨fun p hp => ⟨hI p _ (by rw [hsing p hp]; simp), loc p hp⟩,
          fun p hp q hq => by have := hS.1; grind [Reach.trans, List.head_mem]⟩, (List.mem_singleton.1 hv).symm⟩,
         fun f _ hf => List.mem_singleton.2 (congrArg List.sum (List.map_congr_left fun p hp => by have := hf p hp; simp_all))⟩
      else ⟨[], by simp, fun f hv hf => (hall (covers hS hv hf)).elim⟩
termination_by (size g st, ch.length)

/-- The print time of the full repair, with its proof; or a proof that no single answer exists. -/
def solve2 (g : Grid) : PSum {v // Repair g v} (∀ v, ¬ Repair g v) :=
  let ⟨st, hI, _, hF, hc⟩ := root g
  match search g (cells g) rfl st hI hc [] with
  | ⟨[], _, h2⟩ => .inr fun _ ⟨⟨f, hv⟩, _⟩ => by simpa using h2 f hv (hF f hv)
  | ⟨v :: L, h1, h2⟩ =>
    if he : ∀ w ∈ L, w = v then .inl ⟨v, (h1 v (by simp)).imp fun _ h => h.1, fun f hv => by grind [h2 f hv (hF f hv)]⟩
    else .inr fun w ⟨_, hw⟩ => he fun u hu => by have := h1 u (by simp [hu]); have := h1 v (by simp); grind

def answer2 (g : Grid) : String := match solve2 g with | .inl ⟨v, _⟩ => toString v | .inr _ => "none"

def ex1 := "...#..\n......\nF...F.\nL..7..\n......\n...#.."
def ex3 := "..........\n.|.F..|...\n..|....-..\n...L.F-..J\nL...#...-.\n.....-...|\n..7#L..|..\n|.........\n..||..-.-.\n.........."
#guard (solve (.parse ex1)).1 == 290521
#guard (solve (.parse "...\n.#.\n...")).1 == 50104
#guard (solve (.parse ex3)).1 == 1853455
#guard answer2 (.parse ex1) == "662985"
#guard answer2 (.parse ex3) == "2663193"

def main : IO Unit := do
  let g := Grid.parse (← IO.FS.readFile "day9/9.txt")
  IO.println s!"{(solve g).1} {answer2 g}"
