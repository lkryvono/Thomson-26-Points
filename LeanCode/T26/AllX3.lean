module
public import T26.Finance
public import T26.FoldBridge

@[expose] public section
open T26 T26.Assembly T26.Census T26.Search T26.CaseGeometry 
namespace X3
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
variable {Y : Config} {A : Faceted Y} {t : Tables26} {p : Plan}
namespace S
open T26.Search.Surface T26.Search.Packed T26.Search.Packed.Pilot
def audit (f : Funds A) (t : Tables26) (o : Offer) :=
 ∃ b : P01Tariff.Book, b.check (size o.nstars) (data o.stars)=true ∧ f.cover t b
structure Receipts (A : Faceted Y) (t : Tables26) (p : Plan) where
 b : Batch.Bills
 codes : List ℕ
 result : Batch.Result t (center t) codes b
 attach : ∀ i ∈ codes, i ∈ p.terminals
 mono : ∀ f g : Request, (∀ o, f o → g o) → b.book f → b.book g
 first : Offer
 initial : b.fees (Star.published (size first.nstars) (data first.stars))
 funds : Funds A
 start : audit funds t first
 bills : b.book (audit funds t)
 viewed : b.book (checked t)
theorem realize (v : Valid) (a : Actual A) (r : Receipts A t p)
    (eq : classOf A.atlas=t) (few : (eight A).card ≤ 1) : Run.Here A p := by
  have pay : ∀ o, audit r.funds t o → Paid A t r.funds.due o := by
    rintro o ⟨b,h,k⟩
    exact ⟨b,h,fun _ or => Funds.dominates a k eq or⟩
  exact single v a ⟨r.b,r.codes,r.result,r.attach,r.mono,r.first,r.initial,r.funds.due,
    pay _ r.start,r.mono _ _ pay r.bills,r.viewed⟩ eq few
end S
structure Certificates (p : Plan) : Prop where
 grid : Checks
 free : ∀ z, z ∈ Buckets.Fold ∨ z ∈ Buckets.FoldL → Nonempty (D.Free (decode z))
 excluded : ∀ {Y : Config} (A : Faceted Y), Actual A → index A ∈ Buckets.Floor →
    ∃ l : Lane A, l.p.b < 0
 paid : ∀ {Y : Config} (A : Faceted Y), Actual A → index A ∈ Buckets.FloorL →
    Nonempty (S.Receipts A (decode (index A)) p)
namespace Certificates
variable (c : Certificates p)
include c
theorem counts : Counts := by
  intro Y A a
  rcases Buckets.outside _ (Census.complete a.ready a.max a.eight).1 with l|h|h|h
  · exact l
  · obtain ⟨q,e⟩ := c.excluded _ a h
    exact (q.excluded a e).elim
  · obtain ⟨f⟩ := c.free _ (.inl h)
    exact (D.reject (fold c.grid) a f (profile a).2.2.2.symm).elim
  · exact (two a h).elim
theorem all (a : Actual A) (live : index A ∈ Census.live) : Run.Here A p := by
  rcases Buckets.inside _ live with h|h
  · have u := Buckets.ranges.2 _ h
    rw [(profile a).2.2.1, eight_count] at u
    obtain ⟨r⟩ := c.paid _ a h
    exact S.realize (fold c.grid) a r (profile a).2.2.2.symm u
  · obtain ⟨f⟩ := c.free _ (.inr h)
    exact (D.reject (fold c.grid) a f (profile a).2.2.2.symm).elim
end Certificates
end
end X3
