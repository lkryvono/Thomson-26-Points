module
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section
noncomputable section
namespace Thomson26
open scoped RealInnerProductSpace

abbrev Point := EuclideanSpace ℝ (Fin 3)
abbrev Configuration := Fin 26 → Point

def IsConfiguration (Y : Configuration) : Prop :=
  (∀ i, ‖Y i‖ = 1) ∧ Function.Injective Y

/-- Each unordered pair occurs once. Only distinct points are admissible. -/
def E (Y : Configuration) : ℝ :=
  ∑ i : Fin 26, ∑ j : Fin 26 with i < j, 1 / ‖Y i - Y j‖

/-- Orthogonal maps include reflections. -/
def Congruent (Y Z : Configuration) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 26)),
    ∀ i, Y i = U (Z (σ i))

def IsUniqueMinimizer (Z : Configuration) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    E Z ≤ E Y ∧ (E Y = E Z ↔ Congruent Y Z)

/-- Vanishing tangential force at each point. The diagonal summand is zero. -/
def Stationary (Y : Configuration) : Prop :=
  ∀ i, ∑ j, (‖Y i - Y j‖⁻¹)^3 • (Y j - ⟪Y i, Y j⟫ • Y i) = (0 : Point)

abbrev Parameters := Fin 25 → ℝ

/-- Signed coordinates before normalization. -/
def family (t : Parameters) : Fin 26 → Fin 3 → ℝ :=
  ![![t 0, 1, t 1],
    ![t 2, t 3, -1],
    ![t 4, 1, t 5],
    ![-t 0, -1, t 1],
    ![-1, t 6, t 7],
    ![t 8, -1, t 9],
    ![1, 0, t 10],
    ![1, t 11, t 12],
    ![-1, -t 11, t 12],
    ![t 13, t 14, -1],
    ![-1, 0, t 10],
    ![1, t 15, t 16],
    ![-1, t 17, t 18],
    ![1, -t 6, t 7],
    ![t 19, t 20, 1],
    ![-t 8, 1, t 9],
    ![t 21, t 22, 1],
    ![-t 21, -t 22, 1],
    ![-t 2, -t 3, -1],
    ![-t 19, -t 20, 1],
    ![-t 4, -1, t 5],
    ![1, -t 17, t 18],
    ![-1, t 23, t 24],
    ![1, -t 23, t 24],
    ![-t 13, -t 14, -1],
    ![-1, -t 15, t 16]]

def raw (t : Parameters) (i : Fin 26) : Point := WithLp.toLp 2 (family t i)
def X (t : Parameters) (i : Fin 26) : Point := ‖raw t i‖⁻¹ • raw t i

def lower : Fin 25 → ℤ := ![43698900, 23353037, 33443062, 33966581, 5478260, -51357099, 1818933, -68867439, 31671355, 21120842, 9527467, 84946473, -42690715, 41944098, -54197188, 56506553, 74446256, 89279646, -31999080, 1582859, 79099609, 38295291, -1687940, 64868571, 74530003]
def InBox (t : Parameters) : Prop :=
  ∀ a, (lower a : ℝ) / 100000000 ≤ t a ∧ t a ≤ ((lower a : ℝ) + 1) / 100000000
def IsReference (t : Parameters) : Prop :=
  InBox t ∧ IsConfiguration (X t) ∧ Stationary (X t)

def label : Fin 2 → Fin 26 → Fin 26 := ![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25], ![3, 18, 20, 0, 13, 15, 10, 8, 7, 24, 6, 25, 21, 4, 19, 5, 17, 16, 1, 14, 2, 12, 23, 22, 9, 11]]
def axis : Fin 2 → Fin 3 → Fin 3 := ![![0, 1, 2], ![0, 1, 2]]
def sign : Fin 2 → Fin 3 → ℤ := ![![1, 1, 1], ![-1, -1, 1]]

def Symmetric (Y : Configuration) : Prop :=
  ∀ g i k, Y (label g i) k = (sign g k : ℝ) * Y i (axis g k)

def EnergyRange (Y : Configuration) : Prop :=
  2651333263173565392335715 / 10^22 ≤ E Y ∧ E Y ≤ 2651333263173565392335716 / 10^22

def Statement : Prop :=
  ∃ t, IsReference t ∧ (∀ s, IsReference s → s = t) ∧ Symmetric (X t) ∧
    EnergyRange (X t) ∧ IsUniqueMinimizer (X t)
end Thomson26
