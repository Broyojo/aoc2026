/-! Day 7: locations given by coordinates, offsets and midpoints. Part 1: where is `SHOVEL`?
Part 2: where is `X`? Spec: `parse`, `Sat`, `Located`, and the type of `solve`. -/

attribute [local simp] Rat.zero_add Rat.add_zero Rat.mul_one Rat.one_mul Rat.zero_mul Rat.mul_zero Rat.sub_self

inductive Rule | fix (p : Int × Int) | off (d : Int × Int) (m : String) | mid (a b : String)

def pt (s : String) : Option (Int × Int) :=
  match s.splitOn "," with
  | [x, y] => do some (← (x.replace "+" "").toInt?, ← (y.replace "+" "").toInt?)
  | _ => none

/-- Each line: a name and the rule that places it. -/
def parse (s : String) : List (String × Rule) := (s.splitOn "\n").filterMap fun l =>
  match l.splitOn " " with
  | [n, "is", "at", p] => (pt p).map fun p => (n, .fix p)
  | [n, "is", d, "from", m] => (pt d).map fun d => (n, .off d m)
  | [n, "is", "between", a, "and", b] => some (n, .mid a b)
  | _ => none

/-- `f` places every location so that every instruction holds ("exactly halfway" may be a half point). -/
def Sat (I : List (String × Rule)) (f : String → Rat × Rat) : Prop := ∀ e ∈ I, match e.2 with
  | .fix p => f e.1 = ((p.1 : Rat), (p.2 : Rat))
  | .off d m => f e.1 = ((f m).1 + d.1, (f m).2 + d.2)
  | .mid a b => f e.1 = (((f a).1 + (f b).1) / 2, ((f a).2 + (f b).2) / 2)

/-- The instructions put `t` at `a`: they can all hold, and whenever they all hold, `t` is at `a`. -/
def Located (I : List (String × Rule)) (t : String) (a : Rat × Rat) : Prop :=
  (∃ f, Sat I f) ∧ ∀ f, Sat I f → f t = a

/-! Linear equations `Σ c·g(n) = k`, one coordinate at a time. -/

abbrev Lin := List (String × Rat)

def ev (e : Lin) (g : String → Rat) : Rat := (e.map fun p => p.2 * g p.1).sum

/-- The total coefficient of `v` in `e`. -/
def coef (e : Lin) (v : String) : Rat := ev e fun n => if n = v then 1 else 0

def Holds (g : String → Rat) (r : Lin × Rat) : Prop := ev r.1 g = r.2
def AllHold (S : List (Lin × Rat)) (g : String → Rat) : Prop := ∀ r ∈ S, Holds g r

theorem ev_cons (p : String × Rat) (e g) : ev (p :: e) g = p.2 * g p.1 + ev e g := by simp [ev]

def scale (k : Rat) (e : Lin) : Lin := e.map fun p => (p.1, k * p.2)

theorem ev_scale (k e g) : ev (scale k e) g = k * ev e g := by
  induction e with
  | nil => simp [ev, scale]
  | cons p e ih => simp only [scale, List.map_cons, ev_cons] at *; rw [ih]; grind

theorem ev_append (a b : Lin) (g) : ev (a ++ b) g = ev a g + ev b g := by simp [ev, List.sum_append]

theorem ev_update (e g v x) : ev e (fun n => if n = v then x else g n) = ev e g + coef e v * (x - g v) := by
  induction e with
  | nil => simp [ev, coef]
  | cons p e ih => simp only [coef, ev_cons] at *; rw [ih]; split <;> grind

theorem ev_zero (e : Lin) : ev e (fun _ => 0) = 0 := by induction e <;> simp_all [ev]

theorem ev_split (e v g) : ev e g = coef e v * g v + ev (e.filter fun q => q.1 ≠ v) g := by
  induction e with
  | nil => simp [ev, coef]
  | cons p e ih =>
    simp only [coef, ev_cons, List.filter_cons] at *; rw [ih]
    by_cases h : p.1 = v <;> simp [h, ev_cons] <;> grind

theorem coef_filter {e : Lin} {v u} (h : u ≠ v) : coef (e.filter fun q => q.1 ≠ v) u = coef e u := by
  rw [coef, coef, ev_split e v]; simp [Ne.symm h]

/-- `ev e` only sees the names whose total coefficient is not zero. -/
theorem ev_congr (e : Lin) (g g' : String → Rat) (h : ∀ q ∈ e, coef e q.1 = 0 ∨ g q.1 = g' q.1) : ev e g = ev e g' :=
  match e with
  | [] => rfl
  | p :: e => by
    rw [ev_split _ p.1 g, ev_split _ p.1 g']
    have ih := ev_congr ((p :: e).filter fun q => q.1 ≠ p.1) g g' fun q hq => by
      obtain ⟨hq, hne⟩ := List.mem_filter.1 hq; simp only [decide_eq_true_eq] at hne
      rw [coef_filter hne]; exact h q hq
    rw [ih]; rcases h p (by simp) with h | h <;> simp [h]
termination_by e.length
decreasing_by simp only [List.filter_cons, ne_eq, not_true, decide_false]; simpa using
  Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- `e` with each name once and no zero coefficients (keeps rows short). -/
def norm (e : Lin) : Lin :=
  match e with
  | [] => []
  | p :: e => let r := norm (e.filter fun q => q.1 ≠ p.1)
    if coef (p :: e) p.1 = 0 then r else (p.1, coef (p :: e) p.1) :: r
termination_by e.length
decreasing_by all_goals (simp only [List.length_unattach]; exact Nat.lt_succ_of_le (Nat.le_trans (List.length_filter_le _ _) (by simp)))

theorem ev_norm (e g) : ev (norm e) g = ev e g :=
  match e with
  | [] => by simp [norm, ev]
  | p :: e => by
    have ih := ev_norm (e.filter fun q => q.1 ≠ p.1) g
    rw [norm, ev_split (p :: e) p.1 g]; simp only [List.filter_cons, ne_eq, not_true, decide_false]
    split <;> simp_all [ev_cons]
termination_by e.length
decreasing_by simpa using Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Subtract the right multiple of `r1` (whose `v`-coefficient is 1) to clear `v` from `r`. -/
def sub (v : String) (r1 r : Lin × Rat) : Lin × Rat :=
  if coef r.1 v = 0 then r else (norm (r.1 ++ scale (-coef r.1 v) r1.1), r.2 - coef r.1 v * r1.2)

theorem ev_sub (v r1 r g) : ev (sub v r1 r).1 g = ev r.1 g - coef r.1 v * ev r1.1 g ∧
    (sub v r1 r).2 = r.2 - coef r.1 v * r1.2 := by
  unfold sub; split <;> simp_all [ev_norm, ev_append, ev_scale] <;> grind

theorem coef_sub (v r1 r u) : coef (sub v r1 r).1 u = coef r.1 u - coef r.1 v * coef r1.1 u := (ev_sub ..).1

theorem holds_sub {g v r1 r} (h1 : Holds g r1) : Holds g (sub v r1 r) ↔ Holds g r := by
  have := ev_sub v r1 r g; simp only [Holds] at *; rw [this.1, this.2, h1]; grind

/-! Gauss–Jordan elimination. A definition `(v, r)` has coefficient 1 at its own `v` and 0 at
every other definition's. -/

abbrev Def := String × (Lin × Rat)

def Good (D : List Def) : Prop :=
  (D.map (·.1)).Nodup ∧ ∀ d ∈ D, ∀ d' ∈ D, coef d.2.1 d'.1 = if d'.1 = d.1 then 1 else 0

def DefsHold (D : List Def) (g : String → Rat) : Prop := ∀ d ∈ D, Holds g d.2

def elim : List (Lin × Rat) → List Def → Option (List Def)
  | [], D => some D
  | (e, c) :: S, D => match (e.map (·.1)).find? (coef e · ≠ 0) with
    | none => if c = 0 then elim S D else none
    | some v => let r1 := (norm (scale (coef e v)⁻¹ e), c / coef e v)
      elim (S.map (sub v r1)) ((v, r1) :: D.map fun d => (d.1, sub v r1 d.2))
termination_by S => S.length

theorem elim_spec : ∀ S D, Good D → (∀ r ∈ S, ∀ d ∈ D, coef r.1 d.1 = 0) →
    (∀ D', elim S D = some D' → Good D' ∧ ∀ g, (AllHold S g ∧ DefsHold D g ↔ DefsHold D' g)) ∧
    (elim S D = none → ∀ g, ¬(AllHold S g ∧ DefsHold D g))
  | [], D, hG, _ => by simp [elim, AllHold]; exact hG
  | (e, c) :: S, D, hG, hC => by
    rw [elim]; split
    · rename_i hf
      have h0 : ∀ g, ev e g = 0 := fun g => (ev_congr e g _ fun q hq => .inl (by
        simpa using List.find?_eq_none.1 hf q.1 (List.mem_map_of_mem hq))).trans (ev_zero e)
      have ih := elim_spec S D hG fun r hr => hC r (by simp [hr])
      split
      · subst_vars; refine ⟨fun D' h => ⟨(ih.1 D' h).1, fun g => ?_⟩, fun h g => ?_⟩
        · rw [← (ih.1 D' h).2]; simp [AllHold, Holds, h0]
        · intro ⟨hS, hD⟩; exact ih.2 h g ⟨fun r hr => hS r (by simp [hr]), hD⟩
      · refine ⟨fun _ h => (by cases h), fun _ g ⟨hS, _⟩ => ?_⟩
        have := hS (e, c) (by simp); simp only [Holds, h0] at this; exact ‹¬c = 0› this.symm
    · rename_i v hf
      have hv : coef e v ≠ 0 := by simpa using List.find?_some hf
      generalize hr1 : (norm (scale (coef e v)⁻¹ e), c / coef e v) = r1
      have ev1 : ∀ g, ev r1.1 g = (coef e v)⁻¹ * ev e g := fun g => by rw [← hr1]; simp [ev_norm, ev_scale]
      have c1 : ∀ u, coef r1.1 u = (coef e v)⁻¹ * coef e u := fun u => ev1 _
      have c1v : coef r1.1 v = 1 := by rw [c1]; grind
      have c1D : ∀ d ∈ D, coef r1.1 d.1 = 0 := fun d hd => by rw [c1, hC (e, c) (by simp) d hd]; grind
      have hold1 : ∀ g, Holds g (e, c) ↔ Holds g r1 := fun g => by
        simp only [Holds, ← hr1, ev_norm, ev_scale]; constructor <;> intro h <;> grind
      have ih := elim_spec (S.map (sub v r1)) ((v, r1) :: D.map fun d => (d.1, sub v r1 d.2)) ⟨?_, ?_⟩ ?_
      · refine ⟨fun D' h => ⟨(ih.1 D' h).1, fun g => ?_⟩, fun h g hg => ih.2 h g ?_⟩
        · rw [← (ih.1 D' h).2]
          simp only [AllHold, DefsHold, List.forall_mem_cons, List.forall_mem_map]
          constructor
          · rintro ⟨⟨h1, hS⟩, hD⟩; have h1 := (hold1 g).1 h1
            exact ⟨fun r hr => (holds_sub h1).2 (hS r hr), h1, fun d hd => (holds_sub h1).2 (hD d hd)⟩
          · rintro ⟨hS, h1, hD⟩
            exact ⟨⟨(hold1 g).2 h1, fun r hr => (holds_sub h1).1 (hS r hr)⟩, fun d hd => (holds_sub h1).1 (hD d hd)⟩
        · simp only [AllHold, DefsHold, List.forall_mem_cons, List.forall_mem_map] at *
          obtain ⟨⟨h1, hS⟩, hD⟩ := hg; have h1 := (hold1 g).1 h1
          exact ⟨fun r hr => (holds_sub h1).2 (hS r hr), h1, fun d hd => (holds_sub h1).2 (hD d hd)⟩
      · simp only [List.map_cons, List.map_map, List.nodup_cons, List.mem_map]
        refine ⟨fun ⟨d, hd, e⟩ => ?_, by simpa [Function.comp_def] using hG.1⟩
        have := c1D d hd; simp_all
      · simp only [List.mem_cons, List.mem_map]
        rintro d (rfl | ⟨d, hd, rfl⟩) d' (rfl | ⟨d', hd', rfl⟩)
        · simp [c1v]
        · have := c1D d' hd'; have hne : d'.1 ≠ v := fun e => by simp_all
          simp [this, hne]
        · rw [coef_sub, c1v]; have hne : v ≠ d.1 := fun e => by have := c1D d hd; simp_all
          simp [hne]
        · rw [coef_sub, c1D d' hd', hG.2 d hd d' hd']; simp; grind
      · simp only [List.mem_map, List.mem_cons]
        rintro _ ⟨r, hr, rfl⟩ d (rfl | ⟨d, hd, rfl⟩)
        · rw [coef_sub, c1v]; simp
        · rw [coef_sub, c1D d hd, hC r (by simp [hr]) d hd]; simp
termination_by S => S.length

/-- A solution: set the free names from `b`, then each defined name so its definition holds. -/
def build (D : List Def) (b : String → Rat) : String → Rat :=
  match D with
  | [] => b
  | d :: D => let g := build D b; fun n => if n = d.1 then d.2.2 - ev d.2.1 g + g d.1 else g n

theorem build_spec (b) : ∀ D, Good D → DefsHold D (build D b) ∧ ∀ n ∉ D.map (·.1), build D b n = b n
  | [], _ => ⟨by simp [DefsHold], fun _ _ => rfl⟩
  | d :: D, hG => by
    have hG' : Good D := ⟨(List.nodup_cons.1 hG.1).2, fun x hx y hy => hG.2 x (by simp [hx]) y (by simp [hy])⟩
    obtain ⟨ih, ihf⟩ := build_spec b D hG'
    refine ⟨fun d' hd' => ?_, fun n hn => ?_⟩
    · simp only [build, Holds, ev_update]
      rcases List.mem_cons.1 hd' with rfl | hd'
      · rw [hG.2 d' (by simp) d' (by simp)]; simp; grind
      · have hne : d.1 ≠ d'.1 := fun e => (List.nodup_cons.1 hG.1).1 (List.mem_map.2 ⟨d', hd', e.symm⟩)
        rw [hG.2 d' (by simp [hd']) d (by simp)]; simpa [hne, Holds] using ih d' hd'
    · simp only [List.map_cons, List.mem_cons, not_or] at hn; simp [build, hn.1, ihf n hn.2]

/-- `t` has value `c` in every solution, and there is one. -/
def LocS (S : List (Lin × Rat)) (t : String) (c : Rat) : Prop := (∃ g, AllHold S g) ∧ ∀ g, AllHold S g → g t = c

def solveS (S : List (Lin × Rat)) (t : String) : PSum {c // LocS S t c} (∀ c, ¬ LocS S t c) :=
  have spec := elim_spec S [] ⟨List.nodup_nil, by simp⟩ (by simp)
  match h : elim S [] with
  | none => .inr fun _ ⟨⟨g, hg⟩, _⟩ => spec.2 h g ⟨hg, by simp [DefsHold]⟩
  | some D =>
    have hG := (spec.1 D h).1
    have sol : ∀ g, AllHold S g ↔ DefsHold D g := fun g => by simpa [DefsHold] using (spec.1 D h).2 g
    have ⟨hb, hbf⟩ := build_spec (fun _ => 0) D hG
    match hd : D.find? (·.1 = t) with
    | none =>
      have ht : t ∉ D.map (·.1) := fun ht => by
        obtain ⟨d, hd', e⟩ := List.mem_map.1 ht; exact absurd (List.find?_eq_none.1 hd d hd') (by simp [e])
      have ⟨hb1, hbf1⟩ := build_spec (fun n => if n = t then 1 else 0) D hG
      .inr fun c ⟨_, hc⟩ => by
        have := (hc (build D fun _ => 0) ((sol _).2 hb)).trans (hc _ ((sol _).2 hb1)).symm
        rw [hbf _ ht, hbf1 _ ht] at this; simp at this
    | some d =>
      have hdD := List.mem_of_find?_eq_some hd
      have hdt : d.1 = t := by simpa using List.find?_some hd
      have hdt1 : coef d.2.1 t = 1 := by rw [← hdt, hG.2 d hdD d hdD]; simp
      match hw : (d.2.1.map (·.1)).find? (fun w => w ≠ t && coef d.2.1 w ≠ 0) with
      | none => .inl ⟨d.2.2, ⟨_, (sol _).2 hb⟩, fun g hg => by
          have := (sol g).1 hg d hdD; simp only [Holds] at this; rw [← this]
          rw [ev_congr d.2.1 g (fun n => if n = t then g t else (fun _ => 0) n) fun q hq => ?_, ev_update, ev_zero, hdt1]
          · simp; grind
          · by_cases e : q.1 = t
            · simp [e]
            · exact .inl (by simpa [e] using List.find?_eq_none.1 hw q.1 (List.mem_map_of_mem hq))⟩
      | some w => .inr fun c ⟨_, hc⟩ => by
          have hw' := List.find?_some hw; simp only [Bool.and_eq_true, decide_eq_true_eq] at hw'
          have hwD : w ∉ D.map (·.1) := fun h => by
            obtain ⟨d', hd', e⟩ := List.mem_map.1 h; have := hG.2 d hdD d' hd'
            rw [e, hdt] at this; simp [hw'.1] at this; exact hw'.2 this
          have ⟨hb1, hbf1⟩ := build_spec (fun n => if n = w then 1 else 0) D hG
          have e0 := hb d hdD; have e1 := hb1 d hdD; simp only [Holds] at e0 e1
          rw [ev_congr d.2.1 _ (fun n => if n = t then build D (fun n => if n = w then 1 else 0) t else
            (fun n => if n = w then 1 else build D (fun _ => 0) n) n) fun q hq => ?_] at e1
          · rw [ev_update, ev_update, hdt1, hbf w hwD, hc (build D fun _ => 0) ((sol _).2 hb), hc (build D fun n => if n = w then 1 else 0) ((sol _).2 hb1), e0] at e1
            simp at e1; exact hw'.2 (by grind)
          · by_cases e : q.1 = t
            · simp [e]
            by_cases e' : q.1 = w
            · exact .inr (by simp [e', hw'.1, hbf1 w hwD])
            by_cases hp : q.1 ∈ D.map (·.1)
            · obtain ⟨d', hd', hq'⟩ := List.mem_map.1 hp
              exact .inl (by rw [← hq', hG.2 d hdD d' hd']; simp [hq', hdt, e])
            · exact .inr (by simp [e, e', hbf q.1 hp, hbf1 q.1 hp])

/-! The instructions as equations, x and y separately. -/

def row (i : Bool) (e : String × Rule) : Lin × Rat :=
  let c := fun (p : Int × Int) => ((if i then p.1 else p.2 : Int) : Rat)
  match e.2 with
  | .fix p => ([(e.1, 1)], c p)
  | .off d m => ([(e.1, 1), (m, -1)], c d)
  | .mid a b => ([(e.1, 2), (a, -1), (b, -1)], 0)

theorem sat_iff (I f) : Sat I f ↔ AllHold (I.map (row true)) (fun n => (f n).1) ∧
    AllHold (I.map (row false)) (fun n => (f n).2) := by
  simp only [Sat, AllHold, List.forall_mem_map, ← forall_and]
  refine forall_congr' fun ⟨n, r⟩ => imp_congr_right fun _ => ?_
  cases r <;> simp only [row, Holds, ev, Prod.ext_iff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] <;>
    constructor <;> intro h <;> grind

theorem loc_iff (I t a) : Located I t a ↔ LocS (I.map (row true)) t a.1 ∧ LocS (I.map (row false)) t a.2 := by
  constructor
  · rintro ⟨⟨f, hf⟩, hu⟩; have hf' := (sat_iff I f).1 hf
    exact ⟨⟨⟨_, hf'.1⟩, fun g hg => congrArg Prod.fst (hu (fun n => (g n, (f n).2)) ((sat_iff _ _).2 ⟨hg, hf'.2⟩))⟩,
      ⟨_, hf'.2⟩, fun g hg => congrArg Prod.snd (hu (fun n => ((f n).1, g n)) ((sat_iff _ _).2 ⟨hf'.1, hg⟩))⟩
  · rintro ⟨⟨⟨gx, hx⟩, ux⟩, ⟨gy, hy⟩, uy⟩
    exact ⟨⟨fun n => (gx n, gy n), (sat_iff _ _).2 ⟨hx, hy⟩⟩, fun f hf =>
      Prod.ext (ux _ ((sat_iff I f).1 hf).1) (uy _ ((sat_iff I f).1 hf).2)⟩

/-- Where `t` is, with the proof; or a proof that the instructions don't pin it to one point. -/
def solve (I : List (String × Rule)) (t : String) : PSum {a // Located I t a} (∀ a, ¬ Located I t a) :=
  match solveS (I.map (row true)) t, solveS (I.map (row false)) t with
  | .inl ⟨x, hx⟩, .inl ⟨y, hy⟩ => .inl ⟨(x, y), (loc_iff I t _).2 ⟨hx, hy⟩⟩
  | .inr h, _ => .inr fun a ha => h a.1 ((loc_iff I t a).1 ha).1
  | _, .inr h => .inr fun a ha => h a.2 ((loc_iff I t a).1 ha).2

def answer (I : List (String × Rule)) (t : String) : String :=
  match solve I t with
  | .inl ⟨(x, y), _⟩ => s!"{x},{y}"
  | .inr _ => "nowhere"

def ex := "A is at 10606,13707\nB is +17,-161 from A\nC is -91,+60 from D\nE is at 10379,13888\nG is +0,-0 from H\nSHOVEL is between F and C\nF is at 9960,13817\nD is between E and B"
#guard answer (parse ex) "SHOVEL" == "10185,13797"
#guard answer (parse ex) "G" == "nowhere"

def main : IO Unit := do
  let I := parse (← IO.FS.readFile "day7/7.txt")
  IO.println s!"{answer I "SHOVEL"} {answer I "X"}"
