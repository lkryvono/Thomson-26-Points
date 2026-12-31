module
public import T26.DoubleBook
@[expose] public section
open T26.Search
namespace T26.Twin.Search.Packed.Wild.Settle
open CaseGeometry Face P16 Finset Rims Lanes FP T26.Twin.Search.Surface Assembly
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
variable {Y : Config} {A : Faceted Y} {T : Target} {t : Tables26} {r : Rates} {l m : ℕ → ℕ} {e : P.Entry}
theorem sharp (pad : ∀ j, 26 ≤ j → j<31 → l j=0) (pay : Pay t r e) (q : Quotas T t) (lab : ∀ j, j<26 → Label (T.deg j) (l j) (m j)) :
    2000*(correction t r l m:ℤ) - Gauge.Double.root t ≤
    ∑ j ∈ range 26, income Fold26.sample (T.deg j) (actual T l m j) := by
  change _ - (∑ g ∈ range 5, (classCount t (g+4):ℤ)*(3903716000-G g)) ≤ _
  rw [expenses q, collective pad r q lab]
  push_cast
  rw [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro j hj
  have hd := T.degrees j (lt_trans (mem_range.mp hj) (by decide : 26<31))
  have u := pay.rate (T.deg j-4) (by omega) _ (bucketSpec lab (mem_range.mp hj)).2.1
  rw [show ((T.deg j-4:ℕ):ℤ)+4=T.deg j by omega] at u
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  exact u

theorem option {x a : ℕ} (small : a<36) (h : Fits x a) : a ∈ Gauge.options x := by
  unfold Fits at h
  unfold Gauge.options
  split
  next v => rw [if_pos v] at h; simp [h]
  next v =>
    rw [if_neg v] at h
    have mem {b c : ℕ} (z : allows b c) : c ∈ Gauge.corner b ∨ (b=6 ∧ c=6) := by
      unfold Gauge.corner allows at *
      split <;> simp <;> omega
    rw [List.mem_flatMap]
    refine ⟨a/6, (mem h.2.1).resolve_right (by omega),List.mem_map.mpr ⟨a%6, (mem h.2.2).resolve_right (by omega), by omega⟩⟩
theorem cover (sheets : ∀ z, z<50 → Gauge.sheet z=true) (ok : Gauge.Double.fits t r=true) :
    Pay t r (fun k f => f=Gauge.pay k) := by
  simp only [Gauge.Double.fits,Gauge.Double.rate,Bool.and_eq_true,beq_iff_eq,
    List.all_eq_true,List.mem_range,decide_eq_true_eq] at ok
  refine ⟨ok.1.1,ok.2,?_⟩
  rintro k f rfl x y z xy yz hz rfl a b c ha hb hc u v w
  have h := Gauge.safe (sheets z hz) xy yz (option ha u) (option hb v) (option hc w)
  have pay : Gauge.pay (rank 6 ⟨x,y,z⟩) = Gauge.cap x y z := by
    unfold Gauge.pay rank
    congr 1 <;> simp <;> omega
  rw [pay,ok.1.2]
  simp only [corr,shift,slope,sub_self,ite_self,add_zero,mul_zero]
  exact h
theorem geometry (act : Actual A) (fold : ∃ p u, (Fold26.scheme p u).Valid)
    (sheets : ∀ z, z<50 → Gauge.sheet z=true) (ok : Gauge.Double.fits t r=true)
    {M : Hull27.Atlas} (orient : Run.Orient A M) (g : Ground M t) (σ : Chart) :
    Gauge.Double.Geometry t (g.target σ) r := by
  let T := g.target σ
  have edges : ∀ i j, T.adj i j → A.Edge (pt σ i) (pt σ j) := by
    intro i j h
    rcases orient with rfl|rfl <;> exact h.2.2
  have deg : ∀ i, T.deg i=(A.neighbors (pt σ i)).card := by
    intro i
    rcases orient with rfl|rfl <;> exact congrArg Finset.card (A.nbr_eq _)
  have small : ∀ i j, T.adj i j → i<26 := fun _ _ h => h.1
  obtain ⟨p,tr,h⟩ := fold
  rintro total ks ⟨l,m,n,F,D,lab,rfl,faces,ac,trimmed,rfl⟩ _
  have pad (i) (a : 26 ≤ i) (b : i<31) : l i=0 := by
    have y := lab i b; rw [if_neg (Nat.not_lt_of_ge a)] at y; exact y
  have known (i) (hi : i<26) : Label (T.deg i) (l i) (m i) := by
    have y := lab i (by omega); rw [if_pos hi] at y; exact y
  let fees := Gauge.pay ∘ claim F m D
  have pay := cover sheets ok
  have s := subtotals act.ready act.bounds edges ac (tighten faces small) trimmed known h pay fees (fun _ _ => rfl)
  have b := sharp pad pay (g.quotas σ) known
  rw [earned (p:=p) (tr:=tr) σ _ deg] at b
  let L := actual T l m ∘ nm σ
  have hl (i) : L i<6 := (bucketSpec known (numLt σ i)).2.1
  have all := everything act.ready (Orbit.minimum_ceiling act.minimal).le h hl
  have c := Int.cast_le (R:=ℝ) |>.mpr b
  rw [Int.cast_sum] at c
  have net := (add_le_add s c).trans all
  rw [← Int.cast_add] at net
  have z := Int.cast_nonpos.mp net
  have stride : r.stride=Gauge.stride := by
    simp only [Gauge.Double.fits,Bool.and_eq_true,beq_iff_eq] at ok;exact ok.1.2
  rw [stride] at z
  refine ⟨2000*(correction t r l m:ℤ)-Gauge.Double.root t,2000*((↑(∑ j ∈ range n, fees j):ℤ)-Gauge.stride*n),by omega,by omega,?_⟩
  rw [List.map_map,List.length_map,List.length_range,← List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  unfold fees
  push_cast
  ring_nf
  exact le_rfl
theorem need (act : Actual A) (fold : ∃ p u, (Fold26.scheme p u).Valid)
    (sheets : ∀ z, z<50 → Gauge.sheet z=true) {k : ℕ}
    (ok : Gauge.Double.fits t r=true ∨ (Gauge.Double.idle r=true ∧ k=0))
    {M : Hull27.Atlas} (orient : Run.Orient A M) (g : Ground M t) (σ : Chart) :
    Gauge.Double.Need t (g.target σ) r k := by
  intro u
  exact geometry act fold sheets (ok.resolve_right (fun v => u.elim (· v.2) (· v.1))) orient g σ
end
end T26.Twin.Search.Packed.Wild.Settle
