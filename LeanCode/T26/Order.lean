module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum

/-!
# The constants of this number of points

Every numeral of the library that depends on the number of points is produced from these values. The module
`OrderCheck` states the main results on distances and degrees again with the names given here.
-/

@[expose] public section
namespace T26.Order

/-- Number of points. -/
abbrev points : ℕ := 26
abbrev edges : ℕ := 72
abbrev faces : ℕ := 48
/-- Largest possible number of points of degree 8 in the search. -/
abbrev eights : ℕ := 2
/-- Every distance is larger. -/
noncomputable abbrev separation : ℝ := 0.569
/-- The support function of the hull is larger in every direction. -/
noncomputable abbrev support : ℝ := 0.817
/-- Two points at most this far apart are joined by an edge of the hull. -/
noncomputable abbrev exposed : ℝ := 0.931
/-- Every edge of the hull is shorter. -/
noncomputable abbrev longest : ℝ := 1.144
/-- The shortest side of every face is shorter. -/
noncomputable abbrev side : ℝ := 0.930
/-- Two points at most this far apart have a common neighbour. -/
noncomputable abbrev common : ℝ := 1.149
/-- The distances of two disjoint pairs have a larger sum. -/
noncomputable abbrev disjoint : ℝ := 1.155
/-- Upper bound for the energy of a minimizer. -/
noncomputable abbrev ceiling : ℝ := 265.133326318

theorem euler : edges + 6 = 3*points ∧ faces + 4 = 2*points := by decide
end T26.Order
