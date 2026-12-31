module
public import T26.Signed26.OrbitJoin
public import T26.N26.Points

@[expose] public section
noncomputable section
namespace Signed26.Orbit
open Thomson26 Net T26.Ball T26.Ball.Cert
open scoped RealInnerProductSpace
def eU : ℤ := 4890846615987601539072
theorem same_frame : netXs = N26.x0 := by decide +kernel

theorem net_ready {d : Parameters} (hd : IsReference d) :
    ∃ U : V ≃ₗᵢ[ℝ] V, let Z : Config 26 := U ∘ X d;
      (∀ i : I, Close (xPt N26.x0 i.val) (Z i)) ∧ admissible Z ∧ stationary Z ∧
      energy Z = E (X d) ∧ 2^64 * energy Z ≤ (eU : ℝ) ∧
      ∀ i j : I, i ≠ j → |10^11 * ⟪Z i,Z j⟫ - (gramInt i j : ℝ)| ≤ 1 := by
  obtain ⟨U,h,a,s,e,g⟩ := net_reference hd
  rw [←same_frame]
  refine ⟨U,h,a,s,e,?_,g⟩
  rw [e]
  apply le_trans (mul_le_mul_of_nonneg_left (energy_bounds hd).2 (by norm_num))
  norm_num [eU]
end Signed26.Orbit
