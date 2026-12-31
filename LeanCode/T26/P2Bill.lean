module
public import T26.P2Tariff
public import Mathlib.Data.Int.Cast.Lemmas
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section
namespace T26.P2Tariff
open Search Twin.Search Twin.Search.Packed Twin.Search.Packed.Star Net Finset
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

/-- Common bill after excluding degree nine and higher. Rates use the
    unrestricted five-colour alphabet. Counts always include the centre. -/
structure Bill where
  N : ℕ
  base : ℤ
  g4 : ℤ
  g5 : ℤ
  g6 : ℤ
  g7 : ℤ
  g8 : ℤ
  surplus : ℤ

def Bill.safe (b : Bill) : Prop :=
  0 < b.surplus ∧ ∀ a c d e f : ℕ, a+c+d+e+f=b.N →
    4*a+5*c+6*d+7*e+8*f+12=6*b.N → 3≤f →
    b.surplus ≤ b.base + a*b.g4 + c*b.g5 + d*b.g6 + e*b.g7 + f*b.g8

def bill26 : Bill := ⟨26,-5318209549,-1807029348,-502999903,801029543,2105058988,3466713234,33079612⟩
def bill29 : Bill := ⟨29,-4774626145,-1872579680,-591758527,689062625,1969883778,3305938500,4036860⟩
theorem safe26 : bill26.safe := by
  unfold Bill.safe bill26
  constructor
  · decide +kernel
  · intro a b c d e h t u; dsimp at *; omega
theorem safe29 : bill29.safe := by
  unfold Bill.safe bill29
  constructor
  · decide +kernel
  · intro a b c d e h t u; dsimp at *; omega

def count (N : ℕ) (deg : ℕ → ℕ) (k : ℕ) := ∑ i ∈ range N, if deg i = k then 1 else 0
def Bill.rate (b : Bill) (h : ℕ) : ℤ :=
  (if h=4 then b.g4 else 0) + (if h=5 then b.g5 else 0) +
  (if h=6 then b.g6 else 0) + (if h=7 then b.g7 else 0) + (if h=8 then b.g8 else 0)

structure Contract (b : Bill) (deg : ℕ → ℕ) where
  acct : Account b.N
  budget : acct.budget ≤ -b.base
  floor : ∀ i, i < b.N → b.rate (deg i) ≤ acct.paid i

theorem single_sum (N : ℕ) (deg : ℕ → ℕ) (k : ℕ) (z : ℤ) :
    (∑ i ∈ range N, if deg i=k then z else 0) = (count N deg k:ℤ) * z := by
  unfold count
  rw [Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  split <;> simp

theorem at_most_two {b : Bill} {deg : ℕ → ℕ} (safe : b.safe) (d : Contract b deg)
    (bounds : ∀ i, i<b.N → 4 ≤ deg i ∧ deg i ≤ 8)
    (euler : (∑ i ∈ range b.N, deg i) + 12 = 6*b.N) :
    (range b.N |>.filter fun i => 8 ≤ deg i).card ≤ 2 := by
  let c := count b.N deg
  have nv : c 4 + c 5 + c 6 + c 7 + c 8 = b.N := by
    have eq : (∑ _i ∈ range b.N, (1:ℕ)) = b.N := by simp
    apply Eq.trans _ eq
    simp only [c,count,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := bounds i (mem_range.mp hi)
    split_ifs <;> omega
  have ed : 4*c 4 + 5*c 5 + 6*c 6 + 7*c 7 + 8*c 8 + 12 = 6*b.N := by
    rw [←euler]
    congr 1
    simp only [c,count,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    have := bounds i (mem_range.mp hi)
    split_ifs <;> omega
  have t := (sum_le_sum (s:=range b.N) fun i hi => d.floor i (mem_range.mp hi)).trans
    (d.acct.bound.trans d.budget)
  simp only [Bill.rate,sum_add_distrib,single_sum] at t
  have h8 : (range b.N |>.filter fun i => 8 ≤ deg i).card = c 8 := by
    unfold c count
    have hcard : ∀ s : Finset ℕ, s.card = ∑ _j ∈ s, (1:ℕ) := by simp
    rw [hcard,sum_filter]
    apply sum_congr rfl
    intro i hi
    have := bounds i (mem_range.mp hi)
    split_ifs <;> omega
  rw [h8]
  by_contra! h
  have z := safe.2 _ _ _ _ _ nv ed h
  have hz := safe.1
  unfold c at *
  omega

theorem exclude26 {deg : ℕ → ℕ} (d : Contract bill26 deg)
    (bounds : ∀ i, i<26 → 4 ≤ deg i ∧ deg i ≤ 8)
    (euler : (∑ i ∈ range 26, deg i) = 144) :
    (range 26 |>.filter fun i => 8 ≤ deg i).card ≤ 2 :=
  at_most_two safe26 d bounds (by change (∑ i ∈ range 26, deg i) + 12 = 6*26; rw [euler])
theorem exclude29 {deg : ℕ → ℕ} (d : Contract bill29 deg)
    (bounds : ∀ i, i<29 → 4 ≤ deg i ∧ deg i ≤ 8)
    (euler : (∑ i ∈ range 29, deg i) = 162) :
    (range 29 |>.filter fun i => 8 ≤ deg i).card ≤ 2 :=
  at_most_two safe29 d bounds (by change (∑ i ∈ range 29, deg i) + 12 = 6*29; rw [euler])
end
end T26.P2Tariff

-- The local theorem audit includes private lemmas.
