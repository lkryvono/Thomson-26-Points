module
public import T26.Travel26
public import T26.Issued
public import T26.Redis14
public import T26.Floors26
public import T26.Outer26P0
public import T26.Outer26P1
@[expose] public section
open Finset T26 T26.Assembly T26.Census T26.CaseGeometry T26.Words T26.Rims T26.Face
open G16.Production
namespace X3
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {Y : Config} {A : Faceted Y}
def red (p : Market.Plan) : Redis.Data := ⟨p.patch.K,p.patch.cap,p.patch.z,p.shift⟩
variable {i : Point} {v : ℕ → Point}
structure Spin (A : Faceted Y) (i : Point) (v : ℕ → Point) : Prop where
  edge : ∀ t, A.Edge i (v t)
  wrap : ∀ t, v (t % deg A i) = v t
  inj : Set.InjOn v ↑(range (deg A i))
  entire : (range (deg A i)).image v = A.neighbors i
  turns : (∀ t, A.atlas.turn (v t) i = v (t+1) ∧ A.atlas.turn i (v (t+1)) = v t) ∨
    (∀ t, A.atlas.turn i (v t) = v (t+1) ∧ A.atlas.turn (v (t+1)) i = v t)
theorem adjust (d : Market.Plan) (w : Spin A i v) {h : ℕ} {b : ℕ → ℕ}
    (len : h=deg A i) (eq : ∀ j<h, b j=color A (v j)) :
    d.patch.rim (color A i) h b = (red d).adjust A (color A) i := by
  subst h
  let n := deg A i
  have pos : 0<n := card_pos.mpr ⟨v 0,(A.neighbor_iff ..).mpr (w.edge 0)⟩
  have e (j) : b (j%n)=color A (v j) := (eq _ (Nat.mod_lt j pos)).trans (congrArg _ (w.wrap j))
  have wrap (j) : v (j+n)=v j := (w.wrap _).symm.trans ((congrArg v (Nat.add_mod_right j n)).trans (w.wrap j))
  unfold Flow.Transfer.rim Redis.Data.adjust
  rw [← w.entire,sum_image w.inj]
  rcases w.turns with fw|rv
  · apply sum_congr rfl
    intro j hj
    rw [e,e,e,eq j (mem_range.mp hj)]
    have prev := (fw (j+n-1)).2
    rw [show j+n-1+1=j+n by omega,wrap] at prev
    unfold Redis.Data.inc
    rw [prev,(fw j).1,(fw (j+1)).1]
    rfl
  · let f := (red d).inc A (color A) i
    have q := sum_range_succ' (fun j => f (v j)) n
    have vn : v n=v 0 := by simpa [n] using (w.wrap n).symm
    rw [sum_range_succ,vn] at q
    rw [add_right_cancel q]
    apply sum_congr rfl
    intro j hj
    rw [e,e,e,eq j (mem_range.mp hj)]
    have prev := (rv (j+n-1)).2
    rw [show j+n-1+1=j+n by omega,wrap] at prev
    unfold f Redis.Data.inc
    rw [(rv (j+1)).1,(rv j).2,prev,Redis.Data.rev]
    rfl
theorem baseline {t : Outer.Table} {d : ℤ} (len : t.h.length=35)
    (e : 26 * (26 * t.h.getD 0 0 - t.total 35) - 2*2651333270000 = d) :
    (d:ℝ) = 2*Fix.sc*t.p.base-2*Words.Plan.upper := by
  subst d
  rw [Price.base,t.series_eq len,t.ser_one len]
  change ((26 * (26 * t.h.getD 0 0 - t.total 35) - 2*2651333270000:ℤ):ℝ) =
    2*Fix.sc*((26^2*((t.h.getD 0 0:ℝ)/P16.S)-26*(t.total 35/P16.S))/2)-2*Words.Plan.upper
  norm_num [Fix.sc,P16.S,Words.Plan.upper]
  ring
def rates (b : Bool) := if b then Outer26P1.tab else Outer26P0.tab
def raw (b : Bool) : ℤ := if b then -108438012018 else -103957545118
theorem rated (b : Bool) : (raw b:ℝ) = 2*Fix.sc*(rates b).p.base-2*Words.Plan.upper := by
  cases b
  · exact baseline (t:=Outer26P0.tab) (by decide +kernel) Outer26P0.bill
  · exact baseline (t:=Outer26P1.tab) (by decide +kernel) Outer26P1.bill
theorem legal (b : Bool) : (rates b).p.Valid := by
  cases b
  · exact Outer26P0.tab.valid Outer26P0.cert Outer26P0.admissible (by decide +kernel)
  · exact Outer26P1.tab.valid Outer26P1.cert Outer26P1.admissible (by decide +kernel)
structure Stock where
  b : Radials
  d : G16.Production.Stock
  m : Shelf
  radial : G16.Production.Paid b
  sound : Sound d
  links : m.Valid d
structure Row (c : Stock) (A : Faceted Y) (P : Words.Plan) (p : Market.Plan) (i : Point) where
  q : G16.Orbit.Wheel
  page : Market.Page
  j : ℕ
  ok : page.check p=true
  inside : j<page.length
  h : page.h j=deg A i
  price : page.score j=q.score
  order : ∃ v x rev opts, q.check opts=true ∧ Direction.Invoice c.m c.b c.d A P i q v x rev opts
  word : ∃ v, Spin A i v ∧
    ∀ k<page.h j, page.u j k=color A (v k)
theorem Row.rim {c P p} (r : Row c A P p i) :
    p.patch.rim (color A i) (r.page.h r.j) (r.page.u r.j) = (red p).adjust A (color A) i := by
  obtain ⟨_,o,e⟩ := r.word
  exact adjust p o r.h e
structure Lane (A : Faceted Y) where
  c : Stock
  P : Words.Plan
  p : Market.Plan
  alphabet : Bool
  fixed : P.p = (rates alphabet).p
  shares : ∀ i j k, A.atlas.Tri j i k → P.a i j + P.a j k + P.a k i = 3000000
  rev : ∀ i j, A.Edge i j → P.e i j = -P.e j i
  spoke : ∀ i j, A.Edge i j → P.sp i j = -P.sp j i
  budget : p.check=true
  source : p.diff = raw alphabet
  patch : ¬p.plain=true → p.patch.check=true ∧ (∀ k, k<p.patch.K → p.counts k ≤ p.patch.cap k)
  few : (eight A).card ≤ 1
  cols : ∀ i, color A i < p.patch.K
  counts : ∀ k, k<p.patch.K → p.counts k = n A k
  rows : ∀ i, Row c A P p i
namespace Lane
variable (l : Lane A)
theorem valid : l.P.Valid A :=
  ⟨l.fixed.symm ▸ legal l.alphabet,l.shares,l.rev,l.spoke⟩
theorem diff : (l.p.diff:ℝ) = 2*Fix.sc*l.P.p.base-2*Words.Plan.upper := by
  rw [l.source,l.fixed,rated]
theorem palette (a : Actual A) (v : ¬ l.p.plain=true) : (red l.p).Palette A (color A) 1 := by
  refine ⟨⟨?_,?_,?_⟩,l.cols,?_⟩
  · intro j
    unfold color
    have := a.max j
    omega
  · intro i j ij
    have x : 4 ≤ deg A i := a.ready.four i
    have y : 4 ≤ deg A j := a.ready.four j
    have z : deg A i=4 → deg A j≠4 := a.ready.independent i j ij
    unfold color
    omega
  · have e (i : ℕ) : mark i = Census.one 4 i := by simp [Census.one,mark,eq_comm]
    unfold Rims.count
    simp_rw [e]
    exact (eight_count A).trans_le l.few
  · intro k
    by_cases h : k<l.p.patch.K
    · change n A k ≤ l.p.patch.cap k
      rw [← l.counts _ h]
      exact (l.patch v).2 _ h
    · have off (i) : k ≠ color A i := ne_of_gt ((l.cols i).trans_le (le_of_not_gt h))
      simp [Redis.mult,Redis.one,off]
def fee (i : Point) := (l.rows i).page.fee (l.rows i).j
def score (i : Point) := (l.rows i).q.score
def pay (i : Point) := if l.p.plain then 0 else (red l.p).adjust A (color A) i
theorem sums (f : ℕ → ℤ) :
    ∑ i, f (color A i) = ∑ k ∈ range l.p.patch.K, f k * (l.p.counts k:ℤ) := by
  symm
  calc
   _ = ∑ k ∈ range l.p.patch.K, ∑ i, if k=color A i then f k else 0 := by
      refine sum_congr rfl fun k hk => ?_
      rw [l.counts k (mem_range.mp hk)]
      simp only [n,mult,Census.one,Nat.cast_sum,mul_sum]
      exact sum_congr rfl fun i _ => by split <;> simp
   _ = _ := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by simp [l.cols i]
theorem balance (a : Actual A) : ∑ i, l.pay i ≤ 0 := by
  by_cases e : l.p.plain=true
  · simp [pay,e]
  simp only [pay,if_neg e]
  exact Redis.Data.total_le a.ready (l.palette a e) (l.patch e).1
theorem physical (a : Actual A) : l.p.diff+2*(∑ i,l.score i) ≤ 0 := by
  have t : ∑ i, (l.score i:ℝ) ≤ ∑ i, l.P.bill A i := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨v,x,rev,u,k,r⟩ := (l.rows i).order
    exact Direction.credit r l.c.links l.c.radial l.c.sound a.ready k
  have m := (Words.Plan.hull a.ready l.valid).trans (Words.Plan.ceiling a.minimal)
  have e : (l.p.diff:ℝ)+2*(∑ i,(l.score i:ℝ)) ≤ 0 := by rw [l.diff];linarith only [t,m]
  exact_mod_cast e
theorem total (a : Actual A) : (∑ i, (l.fee i:ℤ)) ≤ l.p.b := by
  have v (i) : 10*((l.fee i:ℤ)+l.p.shift (color A i)-l.pay i) ≤ l.score i-l.p.base (color A i) := by
    let r := l.rows i
    have e := (r.page.bound l.p r.ok r.inside).2
    rw [r.price,show r.page.h r.j - 4 = color A i by rw [r.h];rfl] at e
    unfold fee score pay
    by_cases h : l.p.plain=true
    · rw [if_pos h] at e ⊢
      dsimp [r] at e
      omega
    · rw [if_neg h,r.rim] at e
      rw [if_neg h]
      dsimp [r] at e
      omega
  have q := sum_le_sum (s:=univ) fun i _ => v i
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_sub_distrib,l.sums l.p.shift,l.sums l.p.base] at q
  have b := of_decide_eq_true l.budget
  unfold Market.Plan.due Market.Plan.baseline at b
  have t := l.balance a
  have h := l.physical a
  omega
theorem excluded (a : Actual A) (neg : l.p.b < 0) : False :=
  (not_lt.mpr ((sum_nonneg (fun _ _ => Int.natCast_nonneg _)).trans (l.total a))) neg
end Lane
end
end X3
