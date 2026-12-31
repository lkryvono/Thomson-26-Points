module
public import T26.N26.XBEnd
public import T26.N26.XEnd
public import T26.N26.S1BEnd
public import T26.N26.S1End
public import T26.N26.S2BEnd
public import T26.N26.S2End
public import T26.N26.Gram
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! **The net of balls for 26 points.** A stationary configuration with energy at most that of the minimizer `P`, all distances at
least `569/1000`, and Gram distance at most `t` from a relabelled copy of one of the three centres is congruent to `P`. -/
namespace N26
open Net T26.Ball
open scoped RealInnerProductSpace
set_option maxRecDepth 100000
/-- The upper bound of the energy of the minimizer that all certificates use, units `2⁻⁶⁴`. -/
def eU : ℕ := 4890846615987601539072
variable {P : Config 26}
theorem clear0 (r : Ref x0 eU P) : Clear P (centres P xc) ((56900000000 : ℕ) / 10 ^ 11) (0 : Fin 3) ((0 : ℕ) / 2 ^ 34) ((1803886264 : ℕ) / 2 ^ 34) :=
  (Clear.glue (m := ((824633720 : ℕ) : ℝ) / 2 ^ 34) (m' := ((824633720 : ℕ) : ℝ) / 2 ^ 34) (N26.XB.checks.at r frames rfl 0 rfl (fun _ => rfl) (le_refl eU)) (N26.X.checks.at r frames rfl 0 rfl (fun _ => rfl) (le_refl eU)) (by norm_num))
theorem clear1 (r : Ref x0 eU P) : Clear P (centres P xc) ((56900000000 : ℕ) / 10 ^ 11) (1 : Fin 3) ((0 : ℕ) / 2 ^ 34) ((1803886264 : ℕ) / 2 ^ 34) :=
  (Clear.glue (m := ((584115552 : ℕ) : ℝ) / 2 ^ 34) (m' := ((584115552 : ℕ) : ℝ) / 2 ^ 34) (N26.S1B.checks.at r frames rfl 1 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU)) (N26.S1.checks.at r frames rfl 1 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU)) (by norm_num))
theorem clear2 (r : Ref x0 eU P) : Clear P (centres P xc) ((56900000000 : ℕ) / 10 ^ 11) (2 : Fin 3) ((0 : ℕ) / 2 ^ 34) ((1803886264 : ℕ) / 2 ^ 34) :=
  (Clear.glue (m := ((551473800 : ℕ) : ℝ) / 2 ^ 34) (m' := ((549755813 : ℕ) : ℝ) / 2 ^ 34) (N26.S2B.checks.at r frames rfl 2 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU)) (N26.S2.checks.at r frames rfl 2 rfl (fun h => Bool.noConfusion (show false = true from h)) (le_refl eU)) (by norm_num))
theorem tube26 (r : Ref x0 eU P) : Tube P (centres P xc : Fin 3 → Config 26) ((56900000000 : ℕ) / 10 ^ 11) 0.9001 ((1803886264 : ℕ) / 2 ^ 34) ((9065988 : ℕ) / 2 ^ 20) := by
  refine tube r frames (fun a => ?_) ⟨by positivity, by norm_num⟩ (by norm_num) (by norm_num)
  fin_cases a
  · exact (clear0 r).mono (by norm_num) (by norm_num)
  · exact (clear1 r).mono (by norm_num) (by norm_num)
  · exact (clear2 r).mono (by norm_num) (by norm_num)
/-- **The net theorem for 26 points.** `z` is the integer Gram table of the relabelled copy `C a ∘ σ`, `t` the radius, both in units `10⁻¹¹`. -/
theorem net26 (r : Ref x0 eU P) {Y : Config 26} (hy : admissible Y) (sy : stationary Y) (le : energy Y ≤ energy P)
    (far : ∀ i j, i < j → (569/1000 : ℝ) ≤ chord Y i j) (a : Fin 3) (σ : Equiv.Perm (Fin 26)) (z : Fin 26 → Fin 26 → ℤ) (t : ℕ)
    (hz : ∀ i j, i < j → |10 ^ 11 * ⟪(centres P xc a : Config 26) (σ i), (centres P xc a : Config 26) (σ j)⟫ - (z i j : ℝ)| ≤ 64)
    (ht : t ≤ 90009936000) (h : pairSum (fun i j => (⟪Y i, Y j⟫ - (z i j : ℝ) / 10 ^ 11) ^ 2) ≤ (t : ℝ) / 10 ^ 11) : Congruent Y P := by
  by_contra neq
  have f : Far ((56900000000 : ℕ) / 10 ^ 11) Y := fun i j ij => le_trans (by norm_num) (far i j ij)
  have ht' : (t : ℝ) ≤ 90009936000 := by exact_mod_cast ht
  exact absurd (box_near (tube26 r) hy sy le f neq a σ z t hz (by norm_num) (by norm_num) (by norm_num; linarith)) (not_lt.mpr h)
/-- The tables of the centres `1` and `2`. -/
theorem table26 (a : Fin 3) (ha : a ≠ 0) (i j : Fin 26) :
    |10 ^ 11 * ⟪(centres P xc a : Config 26) i, (centres P xc a : Config 26) j⟫ - (gramZ (cond (a.val == 1) z1 z2) 26 i j : ℝ)| ≤ 64 := by
  fin_cases a
  · exact absurd rfl ha
  · exact gram_sound (frames.unit 1 le_rfl (by norm_num)) gram1 i j
  · exact gram_sound (frames.unit 2 (by norm_num) (by norm_num)) gram2 i j
end N26
