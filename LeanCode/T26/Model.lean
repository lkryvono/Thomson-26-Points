module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import T26.Showcase26

@[expose] public section

/-! Definitions of the statement of `Showcase.lean`: configurations of 26 unit vectors, the energy
and congruence. -/

open scoped BigOperators

namespace T26

abbrev V := EuclideanSpace ℝ (Fin 3)
abbrev Label := Fin 26
abbrev Config := Fin 26 → V

noncomputable def energy (X : Fin 26 → V) : ℝ :=
  ∑ i : Fin 26, ∑ j : Fin 26, if i < j then (‖X i - X j‖)⁻¹ else (0 : ℝ)

def admissible (X : Fin 26 → V) : Prop := Function.Injective X ∧ ∀ i, ‖X i‖ = 1

def Congruent (Y X : Config) : Prop :=
  ∃ (R : V ≃ₗᵢ[ℝ] V) (σ : Equiv.Perm (Fin 26)), ∀ i, Y i = R (X (σ i))

end T26

-- The local theorem audit includes private lemmas.
