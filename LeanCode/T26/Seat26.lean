module
public import T26.Actual26
@[expose] public section
open Finset T26 T26.Assembly T26.Census T26.Search T26.CaseGeometry
namespace X3
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {Y : Config} {A : Faceted Y}
def fours (A : Faceted Y) (i : T26.Label) := (A.neighbors i).filter fun j => deg A j=4
theorem seats (a : Actual A) (i : T26.Label) :
    (fours A i).card + 3*one 0 (color A i) + one 1 (color A i) ≤ 3+one 4 (color A i) := by
  let g := a.ready
  have E {j} (h : j ∈ fours A i) : A.Edge i j := (A.neighbor_iff ..).mp (mem_filter.mp h).1
  let f (j : T26.Label) := A.atlas.turn j i
  have inj : Set.InjOn f ↑(fours A i) := fun _ h _ k e =>
    g.sphere.inj (g.sphere.rev (E h)) (g.sphere.rev (E k)) e
  have sub : (fours A i).image f ⊆ A.neighbors i \ fours A i := by
    intro x h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨k,t⟩ := A.pure_atlas g.geo.admiss (by norm_num) g.geo.cap g.geo.facial j i (g.sphere.rev (E hj))
    unfold f
    rw [t.a.next]
    exact mem_sdiff.mpr ⟨(A.neighbor_iff ..).mpr t.b.edge,
      fun u => g.independent j k (g.sphere.rev t.c.edge) (mem_filter.mp hj).2 (mem_filter.mp u).2⟩
  have bound := card_le_card sub
  rw [card_image_of_injOn inj,card_sdiff_of_subset (show fours A i ⊆ A.neighbors i from filter_subset _ _)] at bound
  change _ ≤ deg A i - _ at bound
  have low : 4 ≤ deg A i := g.four i
  have high := a.max i
  have emp (h : deg A i = 4) : (fours A i).card = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun j z => g.independent i j (E z) h (mem_filter.mp z).2
  unfold color one
  split_ifs <;> first | omega | (have := emp (by omega);omega)

theorem loadFour (a : Actual A) : ∑ i, (fours A i).card = 4*n A 0 := by
  classical
  have univ_filter_mem (s : Finset T26.Label) : univ.filter (fun x => x ∈ s) = s := by ext; simp
  have row (i : T26.Label) : (fours A i).card =
      ∑ j, if i ∈ A.neighbors j then one 0 (color A j) else 0 := by
    rw [← Nat.mul_one (fours A i).card,← Finset.sum_const_nat (f:=fun _ => 1) (by intros; rfl)]
    unfold fours
    rw [sum_filter,← univ_filter_mem (A.neighbors i),sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have e : j ∈ A.neighbors i ↔ i ∈ A.neighbors j :=
      (A.neighbor_iff ..).trans ((Iff.intro a.ready.sphere.rev a.ready.sphere.rev).trans
        (A.neighbor_iff ..).symm)
    have low : 4 ≤ deg A j := a.ready.four j
    simp only [e]
    unfold one color
    split_ifs <;> omega
  simp_rw [row]
  rw [sum_comm]
  unfold n mult
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [← sum_filter,univ_filter_mem,sum_const,smul_eq_mul]
  have low : 4 ≤ deg A j := a.ready.four j
  change deg A j * _ = _
  unfold one color
  split_ifs <;> simp_all only [mul_zero,mul_one] <;> omega

theorem capacity (a : Actual A) : 7*n A 0+n A 1 ≤ 78+n A 4 := by
  have z := sum_le_sum (s:=univ) (fun i _ => seats a i)
  rw [sum_add_distrib,sum_add_distrib,loadFour a,← mul_sum,sum_add_distrib,sum_const] at z
  change 4*n A 0 + 3*n A 0 + n A 1 ≤ 26 • (3:ℕ) + n A 4 at z
  change 4*n A 0 + 3*n A 0 + n A 1 ≤ 78+n A 4 at z
  omega

theorem negative428 : ∀ {Y : Config} (A : Faceted Y), Actual A → index A=428 → False := by
  intro Y A a h
  obtain ⟨x,_,e,_⟩ := profile a
  rw [h] at x e
  have := capacity a
  omega
