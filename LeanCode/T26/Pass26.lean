module
public import T26.Z26SectorTrace
public import T26.Policy26
@[expose] public section
noncomputable section
namespace X3.Direction
open G16 G16.Production T26 T26.Axes T26.Words T26.Face T26.CaseGeometry T26.Assembly T26.Rims
open G16.Bridge (Sectors Palette Call)
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
variable {Y : Config} {A : Faceted Y} {i : T26.Label} {v : ℕ → T26.Label}
    {d : Palette} {m : G16.Production.Shelf} {b : Radials} {w : G16.Production.Stock} {rev : Bool}
theorem Tour.first (g : Tour A i v rev) (h : ℕ) : A.Edge i (start v rev h) := by
  cases rev <;> exact g.edge _
theorem Tour.axes (g : Tour A i v rev) (P : Words.Plan) (h : ℕ) :
    let s := G16.Bridge.orient (P.face A i (start v rev h)) rev
    s.v = chord Y i (v h) ∧ s.u = chord Y i (v (h+1)) := by
  dsimp only [Plan.face]
  rw [g.face]
  cases rev <;> simp [start,finish,G16.Bridge.orient,G16.Bridge.swap,Plan.atTri,chord,norm_sub_rev]
theorem find (hv : Sectors d m b w)
    (act : Actual A) (P : Words.Plan) (e : P.p = (b.T.c b.L).price)
    (tour : Tour A i v rev) (h z J : ℕ)
    (call : Call d (orient (P.face A i (start v rev h)) rev) z J) :
    EitherWay m b w (P.face A i (start v rev h)) z J (d.bin (chord Y i (v h))) (d.bin (chord Y i (v (h+1)))) := by
  have a := hv.locate A act P e i _ (tour.first h) rev z J call
  obtain ⟨l,r⟩ := tour.axes P h
  rw [l,r] at a
  rcases a with a|a
  · exact ⟨rev,a⟩
  · refine ⟨!rev,?_⟩
    cases rev <;> exact a
structure Order (d : Palette) (A : Faceted Y) (P : Words.Plan)
    (i : T26.Label) (q : Orbit.Wheel) (v : ℕ → T26.Label) (rev : Bool) : Prop where
  length : deg A i = q.n+2
  bare : (q.bare:ℝ) ≤ ∑ j ∈ A.neighbors i, P.base i j
  data : ∀ a, ∀ h<q.n+2,
    let y := start v rev h
    let s := orient (P.face A i y) rev
    let o := (q.offer a h).val
    Call d s o.u o.J ∧
    (Call d s o.v o.K ∨ (o.K = o.J ∧ Words.point o.a o.z = 100000000 + o.a*o.u)) ∧
    (o.a:ℝ) = P.a i y ∧
    money (_root_.Speed.G.get o.P (d.bin (chord Y i (v h)))) ≤ P.sp i (v h)
theorem settle {q : Orbit.Wheel} {P : Words.Plan} (hv : Sectors d m b w)
    (act : Actual A) (e : P.p=(b.T.c b.L).price) (tour : Tour A i v rev)
    (r : Order d A P i q v rev) (opts : ℕ → Words.Path.Choices) :
    Invoice m b w A P i q v (fun j => d.bin (chord Y i (v j))) rev opts := by
  refine ⟨tour,r.length,fun _ _ => hv.small _,?_,r.bare,?_⟩
  · rw [←r.length,tour.wrap]
  intro t _ h u
  obtain ⟨x,y,z,s⟩ := r.data t.1 _ u
  exact ⟨find hv act P e tour h _ _ x,y.imp_left (find hv act P e tour h _ _),z,s⟩
