module
public import T26.Finance
@[expose] public section
open T26 T26.CaseGeometry T26.Assembly T26.Search T26.Census T26.Search.Surface T26.Search.Packed Star
namespace X3
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open T26.Market
variable {Y : Config} {A : Faceted Y}
def factor (l : ℕ) := if l=0 then 840 else if l=3 then 0 else 1
def chargeAt (b : P01Tariff.Book) (t : Tables26) (p : Page) (l j k : ℕ) (f : Bool) (r : ℕ) :=
  let h := p.h j
  let x := p.u j
  b.cost l r h (word h k f x) ≤ rate l (center t) (classCount t (center t)) h r
     (tally h (center t) x) (factor l*p.fee j)
def bills (b : P01Tariff.Book) (t : Tables26) (p : Page) (l : ℕ) :=
  (List.range p.length).all fun j => (List.range (p.h j)).all fun k =>
    [false,true].all fun f => (List.range 3).all fun r => @decide (chargeAt b t p l j k f r) (by unfold chargeAt; infer_instance)
def paidBook (b : P01Tariff.Book) (t : Tables26) (p : ℕ → Page) (d : ℕ → Market.Plan) :=
  (List.range 4).all fun l => decide (0<b.B l ∧ (factor l:ℤ)*(d l).b ≤ b.B l) && bills b t (p l) l
def booked (L : Lane A) (p : Page) (d : Market.Plan) :=
  L.p = d ∧ ∀ i, (L.rows i).page = p
def funds (lanes : ℕ → Lane A) : Funds A := ⟨lanes,factor⟩
theorem covered {b : P01Tariff.Book} {t : Tables26} {p : ℕ → Page} {d : ℕ → Market.Plan}
    {lanes : ℕ → Lane A} (ok : paidBook b t p d=true)
    (e : ∀ l, l<4 → booked (lanes l) (p l) (d l)) : (funds lanes).cover t b := by
  intro l hl
  obtain ⟨plan,rows⟩ := e l hl
  have h := List.all_eq_true.mp ok _ (List.mem_range.mpr hl)
  rw [Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,?_,?_⟩
  · rw [← plan] at h
    exact h.1.2
  intro i
  have lookup := rows i
  have hi := ((lanes l).rows i).inside
  rw [lookup] at hi
  have pay := List.all_eq_true.mp h.2 _ (List.mem_range.mpr hi)
  dsimp only [funds,Funds.due,Lane.fee]
  rw [lookup]
  intro k hk f r hr
  have u := List.all_eq_true.mp pay _ (List.mem_range.mpr hk)
  have v := List.all_eq_true.mp u f (by cases f <;> simp)
  exact of_decide_eq_true (List.all_eq_true.mp v _ (List.mem_range.mpr hr))

structure Match (p : Page) (j w h : ℕ) (q : G16.Orbit.Wheel) : Prop where
  inside : j<p.length
  index : p.idx j=w
  hgt : p.h j=h
  size : q.n+2=h
  price : p.score j=q.score
  valid : q.Valid
theorem Match.row {c : Stock} {P : Words.Plan} {p : Page} {d : Market.Plan} {j w h : ℕ}
    {u : Point} {q : G16.Orbit.Wheel} (x : Match p j w h q)
    (ok : p.check d=true) (e : h=deg A u)
    (v : ∃ v, Spin A u v ∧ ∀ k<p.h j, p.u j k=color A (v k))
    (trace : ∀ opts, q.check opts=true → ∃ v b r, Direction.Invoice c.m c.b c.d A P u q v b r opts) :
    ∃ a : Row c A P d u, a.page=p ∧ a.j=j ∧ a.q=q := by
  obtain ⟨opts,z⟩ := x.valid
  obtain ⟨y,b,r,i⟩ := trace _ z
  exact ⟨⟨q,p,j,ok,x.inside,x.hgt.trans e,x.price,⟨y,b,r,opts,z,i⟩,v⟩,rfl,rfl,rfl⟩
