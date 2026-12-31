module
public import T26.Address26
@[expose] public section
noncomputable section
namespace X3.Direction
open G16 G16.Production T26 T26.Words T26.Face T26.CaseGeometry T26.Assembly T26.Rims Finset
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
def start (v : ℕ → T26.Label) (rev : Bool) (h : ℕ) :=
  bif rev then v (h+1) else v h
def finish (v : ℕ → T26.Label) (rev : Bool) (h : ℕ) :=
  bif rev then v h else v (h+1)
variable {Y : Config}
structure Tour (A : Faceted Y) (i : T26.Label) (v : ℕ → T26.Label) (rev : Bool) : Prop where
  edge : ∀ h, A.Edge i (v h)
  face : ∀ h, A.atlas.turn (start v rev h) i = finish v rev h
  wrap : v (deg A i) = v 0
  spokeSum : ∀ f : T26.Label → ℝ,
    ∑ y ∈ A.neighbors i, f y = ∑ h ∈ Finset.range (deg A i), f (v h)
  faceSum : ∀ f : T26.Label → ℝ,
    ∑ y ∈ A.neighbors i, f y = ∑ h ∈ Finset.range (deg A i), f (start v rev h)

def order (w : ℕ → T26.Label) (n k : ℕ) (rev : Bool) (h : ℕ) :=
  w ((k+(bif rev then n-h%n else h%n))%n)

/-- Any cyclic offset in either direction. -/
def Tours : Prop :=
  ∀ {Y : Config} (A : Faceted Y) (i : T26.Label) (w : ℕ → T26.Label),
    Ready26 A → Rims.Wheel A i w → ∀ k rev, Tour A i (order w (deg A i) k rev) rev

def swap (s : Sector) : Sector := ⟨s.p,s.r,s.v,s.u,s.A,s.C,s.B⟩
def orient (s : Sector) (rev : Bool) := bif rev then swap s else s
theorem part_symm (p : Price) (x y z : ℝ) : p.part x y z = p.part x z y := by
  unfold Price.part
  rw [add_comm (y^2) (z^2),mul_comm y z,show x^2-y^2-z^2=x^2-z^2-y^2 by ring]
theorem price_symm (p : Price) (x y z : ℝ) : p.F x z y = p.F x y z := by
  unfold Price.F
  rw [part_symm p x z y,part_symm p z y x,part_symm p y x z]
  ring
theorem angle_symm (x y z : ℝ) : Words.α x y z=Words.α x z y := by
  unfold Words.α CaseGeometry.angle
  rw [mul_comm (Jet.dot.v y) (Jet.dot.v z),mul_comm (1-Jet.dot.v y ^ 2) (1-Jet.dot.v z ^ 2)]
theorem bill_symm (a : Charge) (x y z : ℝ) : a.bill x y z = a.bill x z y := by
  simp only [Charge.bill,angle_symm x y z]
@[simp] theorem swap_R (s : Sector) : (swap s).R=s.R := by
  simp only [Sector.R,swap,price_symm _ s.r s.u s.v,
    bill_symm _ s.r s.v s.u,bill_symm _ s.v s.u s.r,bill_symm _ s.u s.r s.v]
  ring
@[simp] theorem swap_D (s : Sector) : (swap s).Δ=s.Δ := by
  simp only [Sector.Δ,swap,angle_symm s.r s.v s.u]
@[simp] theorem orient_R (s : Sector) (r : Bool) : (orient s r).R=s.R := by cases r <;> simp [orient]
@[simp] theorem orient_D (s : Sector) (r : Bool) : (orient s r).Δ=s.Δ := by cases r <;> simp [orient]

variable {A : Faceted Y} {P : Words.Plan} {u r : T26.Label}
    {m : Shelf} {b : Radials} {d : G16.Production.Stock}
    {q : Orbit.Wheel} {v : ℕ → T26.Label} {rev : Bool}
    {opts : ℕ → Words.Path.Choices} {x : ℕ → ℕ}
theorem mix (g : Ready26 A) {o : Orbit.Offer} {i j : ℕ}
    (hi : i<48) (hj : j<48) (check : o.check = true)
    (x : money (mat o.J i j) ≤ (P.face A u r).R + Words.slope o.u * (P.face A u r).Δ)
    (right : money (mat o.K i j) ≤ (P.face A u r).R + Words.slope o.v * (P.face A u r).Δ ∨
      o.K = o.J ∧ Words.point o.a o.z = 100000000 + o.a*o.u)
    (eq : (o.a:ℝ) = P.a u r) {pay : ℝ} (sp : money (_root_.Speed.G.get o.P i) ≤ pay) :
    price o.U i j ≤ P.part A u r - P.base u r - P.sp u r +
      requested o.z*(P.face A u r).Δ/3000000 + pay := by
  obtain ⟨m,t⟩ := Orbit.Offer.parts check
  have l : price o.U i j ≤ Words.fee o.a (P.face A u r).R (requested o.z) (P.face A u r).Δ
      (price (_root_.Speed.G.byRow o.P) i j) := by
    rcases right with y|⟨a,e⟩
    · exact mix_sound m (show 48*i+j<2304 by omega) x y
        (error_of t (small_dev g P u r))
    · have y : money (mat o.K i j) ≤ (P.face A u r).R + Words.slope o.u * (P.face A u r).Δ := by
        rw [a];exact x
      have z : ((o.y:ℝ)-Words.point o.a o.z)*0 ≤ 3000000*o.tax := by simp
      have v := mix_sound m (show 48*i+j<2304 by omega)
        (R:=(P.face A u r).R + Words.slope o.u * (P.face A u r).Δ) (D:=0)
        (by simpa [mat] using x) (by simpa [mat] using y) z
      have r1 : requested o.z = (o.a:ℝ)*Words.slope o.u := by
        unfold Words.point at e
        have q : (100:ℝ)*o.a + o.z = 100000000 + (o.a:ℝ)*o.u := by exact_mod_cast e
        unfold requested Words.slope
        linarith
      rw [← show Words.fee o.a ((P.face A u r).R + Words.slope o.u * (P.face A u r).Δ) (requested o.z)
        0 (price (_root_.Speed.G.byRow o.P) i j) = Words.fee o.a (P.face A u r).R (requested o.z) (P.face A u r).Δ (price (_root_.Speed.G.byRow o.P) i j) from by
          rw [r1]; unfold Words.fee;ring]
      exact v
  rw [matByRow o.P hi hj,eq] at l
  unfold Words.fee at l
  unfold Plan.part
  linarith only [l,sp]

def EitherWay (m : Shelf) (b : Radials) (d : G16.Production.Stock)
    (s : Sector) (z J i j : ℕ) := ∃ flip, ReadsAt m b d (orient s flip) z J i j
structure Invoice (m : Shelf) (b : Radials) (d : Stock) (A : Faceted Y)
    (P : Words.Plan) (i : T26.Label) (q : Orbit.Wheel) (v : ℕ → T26.Label) (x : ℕ → ℕ) (rev : Bool) (opts : ℕ → Words.Path.Choices) : Prop where
  tour : Tour A i v rev
  length : Assembly.deg A i = q.n+2
  bins : ∀ j<q.n+2, x j<48
  wrap : x (q.n+2) = x 0
  bare : (q.bare:ℝ) ≤ ∑ j ∈ A.neighbors i, P.base i j
  data : ∀ t ∈ opts (x 0), ∀ j<q.n+2,
    let y := start v rev j
    let o := (q.offer t.1 j).val
    EitherWay m b d (P.face A i y) o.u o.J (x j) (x (j+1)) ∧
    (EitherWay m b d (P.face A i y) o.v o.K (x j) (x (j+1)) ∨
      (o.K = o.J ∧ Words.point o.a o.z = 100000000 + o.a*o.u)) ∧
    (o.a:ℝ) = P.a i y ∧ money (_root_.Speed.G.get o.P (x j)) ≤ P.sp i (v j)

theorem credit (h : Invoice m b d A P u q v x rev opts) (pv : m.Valid d)
    (hb : Paid b) (hs : Sound d) (act : Ready26 A)
    (ok : q.check opts = true) : (q.score:ℝ) ≤ P.bill A u := by
  obtain ⟨w,hw⟩ := available hs
  have lower {y J i j z} (r : EitherWay m b d (P.face A u y) z J i j) :
      money (mat J i j) ≤ (P.face A u y).R + Words.slope z*(P.face A u y).Δ := by
    obtain ⟨_,r⟩ := r
    simpa only [orient_R,orient_D] using TraceUse.lower hb hw (fixed pv r w)
  have bins := h.bins
  have wrap := h.wrap
  have tour := h.tour
  have wage : 10*((0:ℕ):ℤ)+q.score ≤ q.score := by simp
  have z := Orbit.Wheel.sound ok wage
  simp only [Ring.check,Ring.fits,Orbit.Wheel.ring,Bool.and_eq_true,List.all_eq_true,
    List.mem_range] at z
  obtain ⟨t,ht,bound⟩ := Words.Path.row z.1.1 bins wrap
    (fun j hj k hk i hi => small_of (z.1.2 j hj k hk i hi))
  let pay (y : T26.Label) := P.part A u y - P.base u y - P.sp u y +
    requested (q.Z t.1)*(P.face A u y).Δ/3000000
  have step (i : ℕ) (hi : i ∈ range (q.n+2)) :
      price (q.M t.1 i) (x i) (x (i+1)) ≤ pay (start v rev i) + P.sp u (v i) := by
    have hi' := mem_range.mp hi
    obtain ⟨l,r,c,p⟩ := h.data _ ht _ hi'
    have g := mix act (bins _ hi') (show x (i+1)<48 from by
      by_cases last : i+1=q.n+2
      · rw [last,wrap];exact bins 0 (by omega)
      · exact bins _ (by omega)) (q.offer t.1 i).property
        (lower l) (r.imp_left fun v => lower v) c p
    rw [Orbit.Wheel.aligned_at ok (bins 0 (by omega)) ht hi'] at g
    exact g
  have f : money q.V ≤ (∑ y ∈ A.neighbors u, pay y) + ∑ y ∈ A.neighbors u, P.sp u y := by
    rw [tour.faceSum,tour.spokeSum,h.length,←sum_add_distrib]
    exact bound.trans (sum_le_sum step)
  unfold pay at f
  rw [sum_add_distrib,sum_sub_distrib,sum_sub_distrib,←sum_div,←mul_sum,
    P.delta act,mul_zero,zero_div,add_zero] at f
  have a : 10*((0:ℕ):ℝ)+(q.score:ℝ) ≤ q.bare+(q.V:ℝ)-_root_.Speed.G.H := by
    exact_mod_cast (of_decide_eq_true z.2)
  unfold money at f
  unfold Plan.bill
  simp only [Nat.cast_zero] at a
  linarith only [f,a,h.bare]
end X3.Direction
end
