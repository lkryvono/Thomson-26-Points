module
public import T26.Relabel
public import T26.DoubleNeed
public import T26.Actual26
public import T26.Twin.Free
public import T26.Gauge26All
@[expose] public section
open T26 T26.Assembly T26.Census T26.Search T26.CaseGeometry
namespace X3
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
def Valid := ∃ p u, (Fold26.scheme p u).Valid
variable {Y : Config} {A : Faceted Y} {t : Tables26}
namespace D
open T26.Twin.Search T26.Twin.Search.Surface T26.Twin.Search.Packed T26.Twin.Search.Packed.Pilot
def checked (t : Tables26) (o : Offer) :=
 (Gauge.Double.fits t o.cost=true ∨ (Gauge.Double.idle o.cost=true ∧ o.nfaces=0)) ∧ Gauge.Double.seen o.faces o.nfaces=true
structure Free (t : Tables26) where
 b : Batch.Bills
 result : Batch.Result t (center t) [] b
 mono : ∀ f g : Request, (∀ o, f o → g o) → b.book f → b.book g
 none : b.book fun o => o.nstars = 0
 fees : b.fees fun _ _ => False
 viewed : b.book (checked t)
theorem reject (v : Valid) (a : Actual A) (f : Free t) : classOf A.atlas ≠ t := by
  apply excluded_free f.result a f.mono f.none f.fees
  intro M or g w u
  apply f.mono _ _ _ f.viewed
  rintro o ⟨ok,s⟩ T x ⟨σ,rfl,_⟩ _
  exact Gauge.Double.checked ok s (Wild.Settle.need a v gauge26All ok or g σ)
theorem aligned {M : Hull27.Atlas} (o : Run.Orient A M) (g : Ground M t) : classOf A.atlas=t := by
  have eq : classOf A.atlas=classOf M := by rcases o with rfl|rfl <;> rfl
  rw [eq]
  unfold classOf
  rw [g.totals 4 (by decide) (by decide),g.totals 5 (by decide) (by decide),
      g.totals 6 (by decide) (by decide),g.totals 7 (by decide) (by decide),g.totals 8 (by decide) (by decide)]
  rfl
end D
open T26.Search.Surface T26.Search.Packed T26.Search.Packed.Pilot
def checked (t : Tables26) (o : Offer) :=
 (Gauge.Single.fits t o.cost=true ∨ (Gauge.Single.idle o.cost=true ∧ o.nfaces=0)) ∧ Gauge.Single.seen o.faces o.nfaces=true
def Paid (A : Faceted Y) (t : Tables26) (s : Point → ℕ → ℕ) (o : Offer) :=
 ∃ b : P01Tariff.Book, b.check (size o.nstars) (data o.stars)=true ∧
   ∀ M, Run.Orient A M → Dominates b M t s
structure Single (A : Faceted Y) (t : Tables26) (p : Plan) where
 b : Batch.Bills
 codes : List ℕ
 result : Batch.Result t (center t) codes b
 attach : ∀ i ∈ codes, i ∈ p.terminals
 mono : ∀ f g : Request, (∀ o, f o → g o) → b.book f → b.book g
 first : Offer
 initial : b.fees (Star.published (size first.nstars) (data first.stars))
 s : Point → ℕ → ℕ
 start : Paid A t s first
 bills : b.book (Paid A t s)
 viewed : b.book (checked t)
theorem single {p : Plan} (v : Valid) (a : Actual A) (f : Single A t p)
    (eq : classOf A.atlas=t) (few : (eight A).card ≤ 1) : Run.Here A p := by
  have faces : FacePrices A t f.b.book := by
    intro M or g w u
    apply f.mono _ _ _ f.viewed
    rintro o ⟨ok,s⟩ T x ⟨σ,rfl,_⟩ _
    exact Gauge.Single.checked ok s (Wild.Settle.need a v gauge26All ok or g σ)
  have st : StarPrices A t f.b.book f.b.fees := by
    refine ⟨fun i => f.s i 0,_,f.initial,?_⟩
    intro M or g w fav u
    obtain ⟨b,h,q⟩ := f.start
    refine ⟨fun σ n => stars n g fav (q _ or) h,?_⟩
    apply f.mono _ _ _ f.bills
    rintro o ⟨c,z,y⟩ T x ⟨σ,rfl,n,_⟩ _
    exact stars n g fav (y _ or) z
  obtain ⟨c,σ,h,r⟩ := closed f.result a few eq st faces
  exact ⟨c,σ,f.attach _ h,r⟩
end
end X3
