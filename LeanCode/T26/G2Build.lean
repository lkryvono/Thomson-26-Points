module
public import T26.G2Lane
public import T26.Assembled26
@[expose] public section
noncomputable section
namespace X3.Registry
open T26 T26.Assembly T26.Census T26.Search T26.CaseGeometry T26.Market T26.Rims G16 G16.Bridge
open T26.Search.Surface T26.Search.Packed Star
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 18000
variable {Y : Config} {A : Faceted Y} {i : Point} {d : Market.Plan} {t : Tables26}
    {f back pay : Data} {sc : Scheme} {N : ℕ} {live alpha : Bool} {st : X3.Stock}

theorem sameWord {m k : ℕ} {u v : ℕ → ℕ} (p : ∀ j<m, u j=v j) (r : Bool) :
    word m k r u=word m k r v := by
  apply digits
  intro j hj
  rw [p _ (show X3.step m k r j < m from Nat.mod_lt _ (by omega))]
theorem sameTally {m k : ℕ} {u v : ℕ → ℕ} (p : ∀ j<m, u j=v j) :
    tally m k u=tally m k v := by
  unfold tally
  exact congrArg Finset.card (Finset.filter_congr (fun j hj => by rw [p j (Finset.mem_range.mp hj)]))

theorem assign (a : Actual A) (b : Sectors sc.palette st.m st.b st.d)
    (priceEq : (rates alpha).p=(st.b.T.c st.b.L).price)
    (fit : sc.Fitted A (tint sc.h.size A)) (x : Pass sc A i f back pay d t live)
    (l : ℕ) (hl : l<4) (active : live=true ∨ l=0) :
    ∃ r : Row st A (policy sc A alpha) (plans d l) i, live=true → ProperRow back pay t l r := by
  have v := x.cert.checked l active
  simp only [agrees,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at v
  obtain ⟨⟨⟨⟨checked,fee⟩,len⟩,score⟩,same⟩ := v
  have eq (j) (hj : j<h (f x.j)) : (page (f x.j) (pay x.j) l).u 0 j=item (f x.j) j :=
    Nat.beq_eq.mp (T26.Lanes.all_true same j hj)
  obtain ⟨opts,z⟩ := x.path
  have travel := Card.schedule fit (rates alpha) x.got x.position
  have settled := Direction.settle b a (P:=policy sc A alpha) priceEq x.got.tour travel opts
  obtain ⟨h0,w,u,p⟩ := x.code
  refine ⟨⟨x.q,_,0,checked,by exact Nat.zero_lt_succ _,len.trans h0,score.trans x.score,
           ⟨_,_,_,opts,z,settled⟩,w,u,?_⟩,?_⟩
  · rw [len]
    exact fun j hj => (eq j hj).trans (p _ hj)
  intro liv
  unfold ProperRow
  dsimp only
  rw [len,fee]
  intro y hz k hk rev r hr
  rw [sameWord eq rev,sameTally eq]
  have v := evidenceRate x.cert l hl liv (by omega) y hz k hk rev r hr
  rwa [budget,x.cert.nearEq liv,x.cert.heightEq] at v

def Booked (A : Faceted Y) (d : Market.Plan) (t : Tables26) (back pay : Data) (live : Bool) (l : ℕ) :=
  ∃ L : Lane A, L.p=plans d l ∧ (live=true → ∀ i, ProperRow back pay t l (L.rows i))
theorem construct (a : Actual A) (v : LaneData A d alpha) (b : Ledger sc f back N d.patch.K)
    (check : Range (audit f pay d t live) 0 N)
    (p : Sectors sc.palette st.m st.b st.d)
    (priceEq : (rates alpha).p=(st.b.T.c st.b.L).price)
    (l : ℕ) (hl : l<4) (act : live=true ∨ l=0) : Booked A d t back pay live l := by
  let x (i : Point) := Classical.choice (visit a v b check i)
  have fit : sc.Fitted A (tint sc.h.size A) :=
    Card.fitted a v.few b.ink (fun i => ⟨_,_,_,_,(x i).got,(x i).position⟩)
  choose rows proper using fun i => assign a p priceEq fit (x i) l hl act
  have policyOK : (policy sc A alpha).Valid A :=
    Proposal.sound _ _ _ (legal _)
  obtain ⟨_,share,odd,flip⟩ := policyOK
  have chk : (plans d l).check=true := by
    by_cases h : l=2
    · exact h.symm ▸ v.alt
    simpa [plans,h] using v.test
  have caps : ¬(plans d l).plain=true →
      (plans d l).patch.check=true ∧ ∀ k, k<(plans d l).patch.K → (plans d l).counts k≤(plans d l).patch.cap k := by
    unfold plans
    split
    · exact fun h => (h rfl).elim
    exact v.patch
  refine ⟨⟨st,policy sc A alpha,plans d l,alpha,rfl,share,odd,flip,chk,?_,caps,v.few,?_,?_,rows⟩,
    rfl,fun z i => proper i z⟩
  · unfold plans;split <;> exact v.source
  · unfold plans;split <;> exact v.cols
  · unfold plans;split <;> exact v.counts

def RatesOK (d : Market.Plan) (b : P01Tariff.Book) :=
  (List.range 4).all fun l => decide (0<b.B l ∧ (factor l:ℤ)*(plans d l).b ≤ b.B l)
theorem settleBills (a : Actual A) (v : LaneData A d alpha) (b : Ledger sc f back N d.patch.K)
    (check : Range (audit f pay d t true) 0 N) (p : Sectors sc.palette st.m st.b st.d)
    (priceEq : (rates alpha).p=(st.b.T.c st.b.L).price) :
    ∃ F : Funds A, ∀ B, RatesOK d B=true → Honors B t back pay → F.cover t B := by
  have get (l : ℕ) := construct a v b check p priceEq (l%4) (Nat.mod_lt _ (by decide)) (.inl rfl)
  unfold Booked at get
  choose L same ok using get
  refine ⟨funds L,?_⟩
  intro B good honor l hl
  have eq := same l
  have u := ok l rfl
  rw [Nat.mod_eq_of_lt hl] at eq u
  have cap := of_decide_eq_true (List.all_eq_true.mp good _ (List.mem_range.mpr hl))
  rw [←eq] at cap
  exact ⟨cap.1,cap.2,fun i => u i B honor⟩
