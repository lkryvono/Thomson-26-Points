module
public import T26.G2Pricing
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

structure LaneData (A : Faceted Y) (d : Market.Plan) (alpha : Bool) : Prop where
  few : (eight A).card ≤ 1
  bound : d.patch.K ≤ 5
  cols : ∀ i, color A i < d.patch.K
  counts : ∀ k, k<d.patch.K → d.counts k=n A k
  test : d.check=true
  source : d.diff=raw alpha
  patch : ¬d.plain=true → d.patch.check=true ∧ ∀ k, k<d.patch.K → d.counts k≤d.patch.cap k
  alt : (plans d 2).check=true

structure Ledger (sc : Scheme) (f back : Data) (N K : ℕ) : Prop where
  ink : sc.Sound
  geometry : Unit sc f 0 N
  orient : Complete f N K
  rank : Range (inverse f back) 0 N

structure Evidence (f back pay : Data) (j : ℕ) (d : Market.Plan) (t : Tables26) (live : Bool) : Prop where
  on : enabled (f j)=true
  heightEq : height (pay j)=h (f j)
  checked : ∀ l, (live=true ∨ l=0) → agrees t d (f j) (pay j) l=true
  nearEq : live=true → near (pay j)=tally (h (f j)) (center t) (item (f j))
  rank : ∀ k<h (f j), ∀ r, back (word (h (f j)) k r (item (f j)))=j+1

theorem eligible (a : Actual A) (v : LaneData A d alpha) {j : ℕ} (u : HasWord A i (f j))
    (ok : inverse f back j=true) (z : audit f pay d t live j=true) :
    Evidence f back pay j d t live := by
  simp only [inverse,Bool.and_eq_true] at ok
  have eq : fitsClass d (f j)=true := by
    unfold fitsClass
    suffices ∀ k≤d.patch.K, T26.Lanes.every (fun m => decide (copies (f j) m ≤ d.counts m)) k=true from
      this _ le_rfl
    intro k
    induction k with
    | zero => intro;rfl
    | succ k ih =>
      intro e
      have r := Nat.beq_eq.mp (T26.Lanes.all_true ok.1 k (by have := v.bound;omega))
      rw [T26.Lanes.every,Bool.and_eq_true,decide_eq_true_eq,r,v.counts k e]
      exact ⟨ih (by omega),limited a u _⟩
  simp only [audit,eq,Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.beq_eq] at z
  obtain ⟨⟨⟨on,hh⟩,base⟩,more⟩ := z
  refine ⟨on,hh,?_,?_,?_⟩
  · intro l used
    by_cases h : l=2
    · subst l
      have le : live=true := used.resolve_right (by decide)
      simp only [le,Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.beq_eq] at more
      exact more.1
    simp only [agrees,plans,page,amt,if_neg h] at *
    exact base
  · intro le
    simp only [le,Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.beq_eq] at more
    exact more.2
  · intro k hk r
    have u := ok.2
    rw [on,Bool.not_true,Bool.false_or] at u
    have p := T26.Lanes.all_true u k hk
    simp only [Bool.and_eq_true,Nat.beq_eq] at p
    cases r
    · exact p.1
    · exact p.2

structure Pass (sc : Scheme) (A : Faceted Y) (i : Point) (f back pay : Data)
    (d : Market.Plan) (t : Tables26) (live : Bool) where
  j : ℕ
  code : HasWord A i (f j)
  cert : Evidence f back pay j d t live
  q : Orbit.Wheel
  path : q.Valid
  score : price (f j)=q.score
  c : Bridge.Card
  v : ℕ → Point
  r : Bool
  got : c.Has A i v r
  position : c.Explains sc q

theorem visit (a : Actual A) (v : LaneData A d alpha) (b : Ledger sc f back N d.patch.K)
    (check : Range (audit f pay d t live) 0 N) (i : Point) :
    Nonempty (Pass sc A i f back pay d t live) := by
  have few := (eight_count A).trans_le v.few
  obtain ⟨j,l,w⟩ := Registry.choose a v.cols few b.orient i
  have e := eligible a v w (b.rank _ (Nat.zero_le _) l) (check _ (Nat.zero_le _) l)
  obtain ⟨q,c,s,y,h,o,z⟩ := b.geometry _ (Nat.zero_le _) l e.on
  obtain ⟨x,r,k⟩ := play w z
  exact ⟨⟨j,w,e,q,h,y,c,x,r,k,o⟩⟩

def policy (sc : Scheme) (A : Faceted Y) (b : Bool) :=
  (sc.args A (tint sc.h.size A)).plan A (rates b)
def ProperRow (back pay : Data) (t : Tables26) (l : ℕ) {P : Words.Plan} {p : Market.Plan}
    (r : Row st A P p i) :=
  ∀ (b : P01Tariff.Book), Honors b t back pay →
  ∀ k<r.page.h r.j, ∀ rev, ∀ loc<3, b.cost l loc (r.page.h r.j) (word (r.page.h r.j) k rev (r.page.u r.j)) ≤
    rate l (center t) (classCount t (center t)) (r.page.h r.j) loc
      (tally (r.page.h r.j) (center t) (r.page.u r.j)) (factor l*r.page.fee r.j)

theorem evidenceRate {j : ℕ} (e : Evidence f back pay j d t live)
    (l : ℕ) (hl : l<4) (active : live=true) (hi : 0<h (f j)) (b : P01Tariff.Book)
    (u : Honors b t back pay) (k : ℕ) (hk : k<h (f j)) (rev : Bool) (r : ℕ) (hr : r<3) :
    b.cost l r (h (f j)) (word (h (f j)) k rev (item (f j))) ≤ budget t (pay j) l r := by
  refine (u _ _ _ _).trans (le_of_eq ?_)
  let z := word (h (f j)) k rev (item (f j))
  change ceiling _ _ _ (12*z+4*r+l)=_
  have h1 : (12*z+4*r+l)/12=z := by omega
  have h2 : (12*z+4*r+l)%4=l := by omega
  have h3 : (12*z+4*r+l)/4%3=r := by omega
  have ep : Nat.beq (height (pay j)) 0=false := by
    rw [e.heightEq];exact Bool.eq_false_iff.mpr (fun z => (Nat.ne_of_gt hi) (Nat.beq_eq.mp z))
  simp only [ceiling,h1,h2,h3,z,e.rank _ hk,Nat.add_sub_cancel,ep]
  rfl
