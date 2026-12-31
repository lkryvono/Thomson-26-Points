module
public import T26.G2Build
public import T26.FacesPaid
@[expose] public section
noncomputable section
namespace X3.Registry
open T26 T26.Assembly T26.Census T26.Search T26.CaseGeometry T26.Rims
open T26.Search.Surface T26.Search.Packed T26.Search.Packed.Pilot
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
variable {Y : Config} {A : Faceted Y} {t : Tables26} {b : P01Tariff.Book}
    {s u : Batch.Shelf} {o : Offer} {bs gs : Batch.Bills} {p : Assembly.Plan}

structure Seen (t : Tables26) (b : P01Tariff.Book) (s : Batch.Shelf) : Prop where
  mono : ∀ f g : Request, (∀ o, f o → g o) → s f → s g
  viewed : s (X3.checked t)
  paid : s fun o => b.check (size o.nstars) (data o.stars)=true

theorem single (o : Offer) (v : X3.checked t o) (ok : b.check (size o.nstars) (data o.stars)=true) :
    Seen t b (fun f => f o) := ⟨fun _ _ h => h o,v,ok⟩
theorem vacant : Seen t b (fun _ => True) := ⟨fun _ _ _ _ => trivial,trivial,trivial⟩
theorem add (h : Seen t b s) (k : Seen t b u) : Seen t b (fun f => s f ∧ u f) :=
  ⟨fun _ _ l g => ⟨h.mono _ _ l g.1,k.mono _ _ l g.2⟩,⟨h.viewed,k.viewed⟩,⟨h.paid,k.paid⟩⟩

structure Checked (t : Tables26) (b : P01Tariff.Book) (o : Offer) (bs : Batch.Bills) : Prop where
  seen : Seen t b bs.book
  initial : bs.fees (Star.published (size o.nstars) (data o.stars))
theorem pair (h : Checked t b o bs) (k : Checked t b o gs) : Checked t b o (Batch.join bs gs) :=
  ⟨add h.seen k.seen,⟨h.initial,k.initial⟩⟩

structure Ready (A : Faceted Y) (t : Tables26) (bs : Batch.Bills) (o : Offer) where
  funds : Funds A
  start : S.audit funds t o
  bills : bs.book (S.audit funds t)
variable {B : P01Tariff.Book} {back pay : Data} {d : Market.Plan} {maps : List ℕ}
theorem funding (c : Checked t b o bs)
    (F : ∃ f : Funds A, ∀ b, RatesOK d b=true → Honors b t back pay → f.cover t b)
    (first : B.check (size o.nstars) (data o.stars)=true)
    (r₁ : RatesOK d B=true) (p₁ : Honors B t back pay)
    (r₂ : RatesOK d b=true) (p₂ : Honors b t back pay) : Nonempty (Ready A t bs o) := by
  obtain ⟨f,ok⟩ := F
  exact ⟨⟨f,⟨B,first,ok B r₁ p₁⟩,c.seen.mono _ _ (fun x h => ⟨b,h,ok b r₂ p₂⟩) c.seen.paid⟩⟩
theorem faces (a : Actual A) (c : Checked t b o bs) : FacePrices A t bs.book := by
  intro M or g w u
  apply c.seen.mono _ _ _ c.seen.viewed
  rintro o ⟨ok,s⟩ T x ⟨σ,rfl,_⟩ _
  exact Gauge.Single.checked ok s (Wild.Settle.need a (fold facesPaid) gauge26All ok or g σ)
theorem starsReady (a : Actual A) (eq : classOf A.atlas=t) (c : Checked t b o bs)
    (r : Nonempty (Ready A t bs o)) : StarPrices A t bs.book bs.fees := by
  obtain ⟨v⟩ := r
  refine ⟨fun i => v.funds.due i 0,_,c.initial,?_⟩
  intro M or g w fav u
  obtain ⟨b,h,q⟩ := v.start
  refine ⟨fun σ n => stars n g fav (Funds.dominates a q eq or) h,?_⟩
  apply c.seen.mono _ _ _ v.bills
  rintro o ⟨c,z,y⟩ T x ⟨σ,rfl,n,_⟩ _
  exact stars n g fav (Funds.dominates a y eq or) z
theorem receipt (c : Checked t b o bs) (r : Nonempty (Ready A t bs o))
    (tree : Batch.Result t (center t) maps bs) (links : ∀ i ∈ maps, i ∈ p.terminals) :
    Nonempty (S.Receipts A t p) := by
  obtain ⟨v⟩ := r
  exact ⟨⟨bs,maps,tree,links,c.seen.mono,o,c.initial,v.funds,v.start,v.bills,c.seen.viewed⟩⟩
