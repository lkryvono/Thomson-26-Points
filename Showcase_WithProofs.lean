module

public import Mathlib.Analysis.InnerProductSpace.PiL2
import T26.Signed26.OrbitRoot
import T26.Join26.Final

@[expose] public section

/-!
# The Thomson problem for 26 points

The Thomson problem asks for the configurations of `N` points on the unit sphere of `ℝ³` that
minimize the Coulomb energy, the sum of the reciprocal distances over all pairs of points.
This file states its solution for `N = 26`: the minimizer is unique up to orthogonal transformations
and relabelling of the points. It consists of thirteen pairs of points, and the two points of each
pair are exchanged by the rotation by `π` about a common axis. The configuration is determined by
twenty-five real numbers, which are the only numbers in a box of side length `10⁻⁸` for which the
twenty-six points are in equilibrium.

The definitions and the statement are those of `Showcase.lean`, word for word. The proof uses the
modules of the library in the folder `LeanCode`.
-/

noncomputable section

namespace Thomson26Points

open Real

/-! ## Configurations and Coulomb energy -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Twenty-six distinct points on the unit sphere. -/
def IsConfiguration (Y : Fin 26 → Point) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- The Coulomb energy, summed over the 325 unordered pairs of points.
(For two equal points Lean evaluates `1 / 0` to `0`; the theorem below concerns configurations
of distinct points only.) -/
def E (Y : Fin 26 → Point) : ℝ :=
  ∑ i : Fin 26, ∑ j : Fin 26 with i < j, 1 / ‖Y i - Y j‖

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels.
Here `Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of
the orthogonal transformations, and `Equiv.Perm (Fin 26)` is the type of the permutations of the
labels `0, …, 25`. -/
def Congruent (Y Z : Fin 26 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 26)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration that attains the global minimum of the energy, and equality occurs
exactly at its congruent copies. -/
def IsUniqueMinimizer (Z : Fin 26 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-! ## Thirteen pairs of points -/

/-- For `(x, y, z) ≠ 0` the point of the unit sphere in the direction of `(x, y, z)`: the vector
divided by its length `√(x² + y² + z²)`. Here `!₂[x, y, z]` is the Euclidean vector with coordinates
`(x, y, z)`. -/
def direction (x y z : ℝ) : Point :=
  (1 / √(x ^ 2 + y ^ 2 + z ^ 2)) • !₂[x, y, z]

/-- The rotation by `π` about the third coordinate axis, `(x, y, z) ↦ (-x, -y, z)`. -/
def halfTurn (v : Point) : Point :=
  !₂[-v 0, -v 1, v 2]

/-- The twenty-six points `X t` of the unit sphere for twenty-five real numbers `t 0, …, t 24`.
Each line contains the two points in the directions `(x, y, z)` and `(-x, -y, z)`, which the
half-turn exchanges; the labels are `0, 1` in the first line, `2, 3` in the second line, and so on
up to `24, 25`.

In every direction one coordinate is `1` or `-1`, because only the direction matters. The remaining
freedom, a rotation about the third axis, is used to make the second coordinate zero in the sixth
line. So the thirteen pairs depend on `12 · 2 + 1 = 25` numbers. Here `![x₀, …, x₂₅]` is the family
with the entries `x₀, …, x₂₅`. -/
def X (t : Fin 25 → ℝ) : Fin 26 → Point :=
  ![direction (t 0) 1 (t 1),       direction (-t 0) (-1) (t 1),
    direction (t 2) (t 3) (-1),    direction (-t 2) (-t 3) (-1),
    direction (t 4) 1 (t 5),       direction (-t 4) (-1) (t 5),
    direction (-1) (t 6) (t 7),    direction 1 (-t 6) (t 7),
    direction (t 8) (-1) (t 9),    direction (-t 8) 1 (t 9),
    direction 1 0 (t 10),          direction (-1) 0 (t 10),
    direction 1 (t 11) (t 12),     direction (-1) (-t 11) (t 12),
    direction (t 13) (t 14) (-1),  direction (-t 13) (-t 14) (-1),
    direction 1 (t 15) (t 16),     direction (-1) (-t 15) (t 16),
    direction (-1) (t 17) (t 18),  direction 1 (-t 17) (t 18),
    direction (t 19) (t 20) 1,     direction (-t 19) (-t 20) 1,
    direction (t 21) (t 22) 1,     direction (-t 21) (-t 22) 1,
    direction (-1) (t 23) (t 24),  direction 1 (-t 23) (t 24)]

/-! ## The twenty-five numbers -/

/-- The configuration `Y` is in equilibrium: at every point `Y i` the component of the Coulomb force
in the tangent plane of the sphere vanishes. The force of `Y j` on `Y i` is
`(Y i - Y j) / ‖Y i - Y j‖³`; for points of the unit sphere its component in the tangent plane at
`Y i` is `-(Y j - ⟨Y i, Y j⟩ Y i) / ‖Y i - Y j‖³`, where `⟨u, v⟩ = inner ℝ u v` is the inner
product. (The term with `j = i` is zero.) These are the equations for the critical points of the
energy on the product of twenty-six spheres. -/
def IsEquilibrium (Y : Fin 26 → Point) : Prop :=
  ∀ i, ∑ j, (1 / ‖Y i - Y j‖ ^ 3) • (Y j - inner ℝ (Y i) (Y j) • Y i) = 0

/-- The lower ends of the twenty-five intervals in the next definition. -/
def t₀ : Fin 25 → ℝ :=
  ![0.43698900, 0.23353037, 0.33443062, 0.33966581, 0.05478260, -0.51357099, 0.01818933,
    -0.68867439, 0.31671355, 0.21120842, 0.09527467, 0.84946473, -0.42690715, 0.41944098,
    -0.54197188, 0.56506553, 0.74446256, 0.89279646, -0.31999080, 0.01582859, 0.79099609,
    0.38295291, -0.01687940, 0.64868571, 0.74530003]

/-- `t` is a reference point: every `t k` lies in the interval of length `10⁻⁸` that begins at
`t₀ k`, and the twenty-six points `X t` are in equilibrium. -/
def IsReferencePoint (t : Fin 25 → ℝ) : Prop :=
  (∀ k, t₀ k ≤ t k ∧ t k ≤ t₀ k + 1 / 10 ^ 8) ∧ IsEquilibrium (X t)

/-! ## The proof

The module `T26.Join26.Final` proves the proposition `Thomson26.Statement` of the module
`T26.Signed26.Showcase`, which describes the same configuration in the notation of the proof, with
another order of the labels. The lemmas below translate the definitions of that module into those of
this file. -/

/-- A direction is the vector divided by its norm. -/
private theorem direction_eq (x y z : ℝ) :
    direction x y z = ‖(!₂[x, y, z] : Point)‖⁻¹ • (!₂[x, y, z] : Point) := by
  rw [direction, one_div, EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three]

/-- The label in the proof of the point with the label `i`. -/
private def order : Fin 26 → Fin 26 :=
  ![0, 3, 1, 18, 2, 20, 4, 13, 5, 15, 6, 10, 7, 8, 9, 24, 11, 25, 12, 21, 14, 19, 16, 17, 22, 23]

/-- The change of the labels as a permutation. -/
private def relabel : Equiv.Perm (Fin 26) :=
  Equiv.ofBijective order (by rw [← Finite.injective_iff_bijective]; decide)

/-- The points `X t` are the points of the proof, in the order `relabel`. -/
private theorem X_eq (t : Fin 25 → ℝ) : X t = Thomson26.X t ∘ relabel := by
  funext i
  fin_cases i <;> exact direction_eq _ _ _

/-- The equations of equilibrium are those of the proof, in every order of the labels. -/
private theorem isEquilibrium_iff (Y : Fin 26 → Point) (σ : Equiv.Perm (Fin 26)) :
    IsEquilibrium (Y ∘ σ) ↔ Thomson26.Stationary Y := by
  have h (i : Fin 26) :
      (∑ j, (1 / ‖Y (σ i) - Y (σ j)‖ ^ 3) • (Y (σ j) - inner ℝ (Y (σ i)) (Y (σ j)) • Y (σ i))) =
        ∑ j, (‖Y (σ i) - Y j‖⁻¹) ^ 3 • (Y j - inner ℝ (Y (σ i)) (Y j) • Y (σ i)) := by
    simp only [one_div, ← inv_pow]
    exact Equiv.sum_comp σ
      (fun j => (‖Y (σ i) - Y j‖⁻¹) ^ 3 • (Y j - inner ℝ (Y (σ i)) (Y j) • Y (σ i)))
  simp only [IsEquilibrium, Thomson26.Stationary, Function.comp_apply, h]
  exact σ.forall_congr_left.trans (by simp)

/-- The box is the box of the proof. -/
private theorem box_iff (t : Fin 25 → ℝ) :
    (∀ k, t₀ k ≤ t k ∧ t k ≤ t₀ k + 1 / 10 ^ 8) ↔ Thomson26.InBox t := by
  refine forall_congr' fun k => ?_
  have h : t₀ k = (Thomson26.lower k : ℝ) / 100000000 := by
    fin_cases k <;> norm_num [t₀, Thomson26.lower]
  have h' : t₀ k + 1 / 10 ^ 8 = ((Thomson26.lower k : ℝ) + 1) / 100000000 := by
    rw [h]; ring
  rw [h', h]

/-- A reference point is a reference point of the proof. There it is part of the definition that the
twenty-six points are distinct; `Signed26.Orbit.regular` proves this for all points of the box. -/
private theorem isReferencePoint_iff (t : Fin 25 → ℝ) :
    IsReferencePoint t ↔ Thomson26.IsReference t := by
  rw [IsReferencePoint, box_iff, X_eq, isEquilibrium_iff]
  exact ⟨fun h => ⟨h.1, Signed26.Orbit.regular (Signed26.Orbit.fit_large
      (Signed26.Orbit.near_of_box h.1)), h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- Congruence does not depend on the order of the labels. -/
private theorem congruent_iff (Y Z : Fin 26 → Point) (σ : Equiv.Perm (Fin 26)) :
    Congruent Y (Z ∘ σ) ↔ Thomson26.Congruent Y Z := by
  constructor
  · rintro ⟨U, τ, h⟩
    exact ⟨U, τ.trans σ, h⟩
  · rintro ⟨U, τ, h⟩
    exact ⟨U, τ.trans σ.symm, fun i => by simpa using h i⟩

/-- A unique minimizer remains a unique minimizer in every order of the labels. -/
private theorem isUniqueMinimizer {Z : Fin 26 → Point} (h : Thomson26.IsUniqueMinimizer Z)
    (σ : Equiv.Perm (Fin 26)) : E (Z ∘ σ) = Thomson26.E Z ∧ IsUniqueMinimizer (Z ∘ σ) := by
  have conf : IsConfiguration (Z ∘ σ) := ⟨fun i => h.1.1 (σ i), h.1.2.comp σ.injective⟩
  have energy : E (Z ∘ σ) = Thomson26.E Z :=
    (h.2 _ conf).2.2 ⟨LinearIsometryEquiv.refl ℝ Point, σ, fun _ => rfl⟩
  refine ⟨energy, conf, fun Y hY => ?_⟩
  rw [energy, congruent_iff]
  exact h.2 Y hY

/-- Changing the signs of the first two coordinates of a direction is the half-turn. -/
private theorem direction_halfTurn {x y z x' y' : ℝ} (hx : x' = -x) (hy : y' = -y) :
    direction x' y' z = halfTurn (direction x y z) := by
  subst hx hy
  ext k
  fin_cases k <;> simp [direction, halfTurn]

/-- The label of the other point of the pair. -/
private def other : Fin 26 → Fin 26 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10, 13, 12, 15, 14, 17, 16, 19, 18, 21, 20, 23, 22, 25, 24]

/-- The half-turn exchanges the two points of each pair. -/
private theorem X_other (t : Fin 25 → ℝ) (i : Fin 26) : X t (other i) = halfTurn (X t i) := by
  fin_cases i <;> exact direction_halfTurn (by norm_num) (by norm_num)

/-! ## The main theorem -/

/-- **The Thomson problem for 26 points.** There are twenty-five real numbers `t = (t 0, …, t 24)`
with the following properties.

* `t` is the only reference point: it is the only point of the box
  `t₀ k ≤ t k ≤ t₀ k + 10⁻⁸`, `k = 0, …, 24`, for which the twenty-six points `X t` are in
  equilibrium. This determines the numbers.
* The half-turn about the third axis maps the set of the points `X t` onto itself.
* The energy of `X t` is known to twenty-one decimal places.
* `X t` is a configuration of 26 distinct points on the unit sphere, every such configuration `Y`
  satisfies `E (X t) ≤ E Y`, and equality holds exactly when `Y` arises from `X t` by an orthogonal
  transformation and a relabelling of the points. That the 26 points are distinct is part of the
  assertion, and it is proved, not assumed. -/
theorem thomson_26_points :
    ∃ t : Fin 25 → ℝ,
      (∀ s, IsReferencePoint s ↔ s = t) ∧
      (∀ i, ∃ j, X t j = halfTurn (X t i)) ∧
      (265.1333263173565392335715 ≤ E (X t) ∧ E (X t) ≤ 265.1333263173565392335716) ∧
      IsUniqueMinimizer (X t) := by
  obtain ⟨t, ht, huniq, -, henergy, hmin⟩ := T26.thomson26
  obtain ⟨hE, hunique⟩ := isUniqueMinimizer hmin relabel
  rw [← X_eq] at hE hunique
  refine ⟨t, fun s => ?_, fun i => ⟨other i, X_other t i⟩, ?_, hunique⟩
  · -- the reference point exists and is unique
    rw [isReferencePoint_iff]
    exact ⟨huniq s, by rintro rfl; exact ht⟩
  · -- the energy
    rw [hE]
    refine ⟨le_trans (by norm_num) henergy.1, henergy.2.trans (by norm_num)⟩

end Thomson26Points

end

/-- info: 'Thomson26Points.thomson_26_points' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Thomson26Points.thomson_26_points
