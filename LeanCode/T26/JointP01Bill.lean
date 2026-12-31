module
public import T26.JointP01Tariff
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace T26.P01Tariff
open Search Search.Packed Search.Packed.Star Net Finset
noncomputable section
set_option maxHeartbeats 1600000

/- The signed raw fees are floors in 10^-9 units. The source and transfer
   inequalities are the two geometric inputs. Every other condition is a
   comparison on words or integers. A zero transfer gives the direct lane. -/
structure Account (N : ℕ) where
  raw : ℕ → ℤ
  transfer : ℕ → ℤ
  budget : ℤ
  source : (∑ i ∈ range N, raw i) ≤ budget
  balance : (∑ i ∈ range N, transfer i) ≤ 0

def Account.paid {N : ℕ} (a : Account N) (i : ℕ) := a.raw i + a.transfer i
theorem Account.bound {N : ℕ} (a : Account N) : (∑ i ∈ range N, a.paid i) ≤ a.budget := by
  simp only [paid,sum_add_distrib]
  exact (add_le_add a.source a.balance).trans (add_zero _).le

structure Lane (N : ℕ) (B : ℕ) where
  a : Account N
  cost : ℕ → ℕ
  low : ℕ → ℤ
  floor : ∀ i, i<N → (cost i:ℤ)+low i ≤ a.paid i
  rounded : a.budget - (∑ i ∈ range N, low i) ≤ (B:ℤ)

theorem Lane.sum {N B : ℕ} (x : Lane N B) : (∑ i ∈ range N, x.cost i) ≤ B := by
  have t := (sum_le_sum (s:=range N) fun i hi => x.floor i (mem_range.mp hi)).trans x.a.bound
  rw [sum_add_distrib] at t
  exact_mod_cast (le_sub_iff_add_le.mpr t).trans x.rounded

/-- Two eights. Neither the key decoder nor the lane check presumes
    the number of eights. The caller supplies the appropriate accounts. -/
theorem two_eights {N : ℕ} {a : Book} {t : Tables26} {T : Target} {b : Size26} {d : Data26}
    (ok : a.check b d = true)
    (support : ∀ i j, T.adj i j → i < N)
    (inputs : ∀ l, l<4 → 0<a.B l ∧
      ∃ x : Lane N (a.B l), a.full t T N x.cost l) :
    Star.PriceOK t T b d := by
  apply Book.settle ok support
  intro l hl
  obtain ⟨p,x,h⟩ := inputs l hl
  exact ⟨p,x.cost,h,x.sum⟩

end
end T26.P01Tariff
