module
public import T26.R6.PlaneT
public import T26.R6.Checks
public import T26.R6.Degrees
@[expose] public section
namespace T26.Wide.T
open Rims CaseGeometry Face Finset Assembly
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
theorem ceiling (faces : Faces B.plane) (verified : Many B.plane L) : P12 := by
  intro Y A hy b g hi
  by_contra! h
  have card : (univ : Finset Label).card = 26 := by simp [Label]
  exact many faces verified A hy b g hi (show 3 ≤ _ from h)
    (by change _ ≤ 26; rw [← card]; exact card_le_univ _)

def bonus : Line := { L with b := L.b + 205252921 }
theorem premium : B.plane.Words bonus 3 7 := by
  refine Book.words (b:=109929928780593) (by decide) (by decide) (by decide)
    (by decide +kernel) ?_ (by decide +kernel)
  intro l hl
  rw [show B.labels 3 = [9, 10, 11] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel

theorem two (faces : Faces B.plane) (verified : Many B.plane L) {Y : Config} (A : Faceted Y)
    (hy : minimizes Y) (b : Bounds26 Y) (g : Ready26 A) (hi : ∀ i, deg A i ≤ 8)
    (e : 2 ≤ (eight A).card)
    (u : 3 ≤ (univ.filter fun i => deg A i = 7).card) : False := by
  let c (i : Label) := deg A i - 4
  have low (i) : 4 ≤ deg A i := g.four i
  have num : count c = (eight A).card := mark_count (deg A)
  have co : Coloring A c B.plane.cap := by
    refine ⟨fun i => ?_,?_,?_⟩
    · have := hi i; unfold c; omega
    · intro i j h
      have n : deg A i = 4 → deg A j ≠ 4 := g.independent _ _ h
      have li := low i
      have lj := low j
      unfold c
      omega
    · rw [num]; change _ ≤ 26; simpa [Label] using (card_le_univ (eight A))
  obtain ⟨p,v,h⟩ := faces
  apply Plane.impossible hy g b co h verified.sectors
    (fun i => L.eval (c i) (deg A i) + if deg A i = 7 then 205252921 else 0)
  · intro i
    by_cases q : deg A i = 7
    · have a : B.plane.Bill bonus (c i) (deg A i) := by
        unfold c; rw [q]; exact Or.inl premium
      rw [if_pos q,show L.eval (c i) (deg A i) + 205252921 =
          bonus.eval (c i) (deg A i) by simp only [Line.eval,bonus]; ring]
      exact Plane.lower g co a
    · rw [if_neg q,add_zero]
      exact Plane.lower g co (many_word verified _ (low i) (hi i))
  · have card : (univ : Finset Label).card = 26 := by simp [Label]
    have sum : (∑ i, deg A i) = 144 := g.degrees
    rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
    simp only [Line.eval,sum_add_distrib,← mul_sum,← Nat.cast_sum,sum_const,card,nsmul_eq_mul,sum]
    rw [← num] at e
    unfold count at e
    change (2651333270000 : ℤ) ≤ 2598151174515 +
      ((26 * (-70167789552) + 13028076234 * 144 + 523898344 * (↑(∑ i, mark (c i)) : ℤ)) +
       ↑(univ.filter fun i => deg A i = 7).card * 205252921) - 48 * 1400000
    omega
end
end T26.Wide.T
