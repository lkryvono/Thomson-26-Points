module
public import T26.JointP2Bill
public import T26.JointP01Bill
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
@[expose] public section
open Finset
namespace T26.Flow
noncomputable section
set_option maxHeartbeats 2400000
-- Six distinct vertices about a face. Same incidence order as Tags17 and Redis14.
def edges (a b c x y w : ℕ) :=
  0<a+b ∧ 0<b+c ∧ 0<c+a ∧ 0<b+x ∧ 0<c+x ∧ 0<c+y ∧ 0<a+y ∧ 0<a+w ∧ 0<b+w
instance (a b c x y w : ℕ) : Decidable (edges a b c x y w) := by unfold edges;infer_instance
def one (i j : ℕ) := if i=j then 1 else 0
structure Transfer where
  K : ℕ
  cap : ℕ → ℕ
  z : ℕ → ℤ
namespace Transfer
variable (d : Transfer)
def bid (a w b c y : ℕ) :=
  a*d.K^4 + min (w+d.K*(b+d.K*(c+d.K*y))) (y+d.K*(c+d.K*(b+d.K*w)))
def Z (a w b c y : ℕ) := d.z (d.bid a w b c y)
def within (a b c x y w : ℕ) :=
  (List.range d.K).all fun q => Nat.ble
    (one q a+one q b+one q c+one q x+one q y+one q w) (d.cap q)
def charge (a b c x y w : ℕ) := d.Z a w b c y+d.Z b x c a w+d.Z c y a b x
def pass (a b c x y w : ℕ) :=
  if edges a b c x y w then
    if d.within a b c x y w then decide (d.charge a b c x y w ≤ 0)
    else true
  else true
def check :=
  let v := List.range d.K
  v.all fun a => v.all fun b => v.all fun c => v.all fun x => v.all fun y => v.all (d.pass a b c x y)
def rim (a h : ℕ) (u : ℕ → ℕ) :=
  ∑ j ∈ range h, d.Z a (u ((j+h-1)%h)) (u j) (u ((j+1)%h)) (u ((j+2)%h))
structure Face (r : Transfer) where
  a : Fin r.K
  b : Fin r.K
  c : Fin r.K
  x : Fin r.K
  y : Fin r.K
  w : Fin r.K
  ok : edges a b c x y w
  rare : r.within a b c x y w = true
def fee (p : d.Face) := d.charge p.a p.b p.c p.x p.y p.w
theorem single (h : d.check = true) (p : d.Face) : d.fee p ≤ 0 := by
  simp only [check,List.all_eq_true,List.mem_range] at h
  have t := h _ p.a.isLt _ p.b.isLt _ p.c.isLt _ p.x.isLt _ p.y.isLt _ p.w.isLt
  rw [pass,if_pos p.ok,if_pos p.rare,decide_eq_true_eq] at t
  exact t
end Transfer

-- Units of source F are 10^-10. Each loss is a real sum of geometric lower
-- matrices for one cyclic word. The plan's harmonic and edge remainders are
-- retained separately so that the floor has only one rounding.
structure Source (N : ℕ) where
  H0 : ℤ
  tail : ℤ
  U : ℤ
  E : ℝ
  loss : ℕ → ℝ
  harmonic : ℝ
  edge : ℝ
  h : 0 ≤ harmonic
  e : 0 ≤ edge
  cut : E*10000000000 ≤ U
  split : (N:ℝ)*(((N:ℝ)-1)*H0-tail) + harmonic + edge +
    2*(∑ i ∈ range N, loss i) ≤ 2*(E*10000000000)
namespace Source
variable {N : ℕ} (p : Source N)
def diff := (N:ℤ)*(((N:ℤ)-1)*p.H0-p.tail) - 2*p.U
theorem raw (score : ℕ → ℤ) (projected : ∀ i, i<N → (score i:ℝ) ≤ p.loss i) :
    p.diff+2*(∑ i ∈ range N, score i) ≤ 0 := by
  have s := sum_le_sum (s:=range N) fun i h => projected i (mem_range.mp h)
  have t : (p.diff:ℝ)+2*(∑ i ∈ range N, (score i:ℝ)) ≤ 0 := by
    unfold diff
    push_cast
    linarith only [s,p.h,p.e,p.cut,p.split]
  exact_mod_cast t
end Source
structure Receipt (N : ℕ) where
  src : Source N
  score : ℕ → ℤ
  projected : ∀ i, i<N → (score i:ℝ) ≤ src.loss i
  base : ℕ → ℤ
  patch : Transfer
  valid : patch.check = true
  arity : ℕ → ℕ
  letters : ℕ → ℕ → ℕ
  faces : ℕ → patch.Face
  incidence :
    (∑ i ∈ range N, patch.rim (arity i-4) (arity i) (letters i)) =
    ∑ f ∈ range (2*N-4), patch.fee (faces f)
namespace Receipt
variable {N B : ℕ} (r : Receipt N)
def raw (i : ℕ) := (r.score i-r.base i)/10
def fee (i : ℕ) := r.patch.rim (r.arity i-4) (r.arity i) (r.letters i)
def budget := -((r.src.diff + 2*(∑ i ∈ range N, r.base i))/20)
theorem price : (∑ i ∈ range N, r.raw i) ≤ r.budget := by
  have z := r.src.raw r.score r.projected
  have s : 20*(∑ i ∈ range N, r.raw i) ≤ 2*(∑ i ∈ range N, r.score i) -
      2*(∑ i ∈ range N, r.base i) := by
    simp only [mul_sum,←sum_sub_distrib]
    apply sum_le_sum
    intro i _
    unfold raw
    omega
  unfold budget
  omega
theorem balance : (∑ i ∈ range N, r.fee i) ≤ 0 := by
  unfold fee
  rw [r.incidence]
  exact sum_nonpos fun f _ => r.patch.single r.valid (r.faces f)
def account : P2Tariff.Account N := ⟨r.raw,r.fee,r.budget,r.price,r.balance⟩
def direct : P01Tariff.Account N := ⟨r.raw,r.fee,r.budget,r.price,r.balance⟩
structure Floor (p : Receipt N) (b : ℕ) where
  cost : ℕ → ℕ
  low : ℕ → ℤ
  wheel : ∀ i, i<N → (cost i:ℤ)+low i ≤ p.raw i + p.fee i
  bill : p.budget - (∑ i ∈ range N, low i) ≤ (b:ℤ)
def lane2 (f : r.Floor B) : P2Tariff.Lane N B := ⟨r.account,f.cost,f.low,f.wheel,f.bill⟩
def lane01 (f : r.Floor B) : P01Tariff.Lane N B := ⟨r.direct,f.cost,f.low,f.wheel,f.bill⟩
end Receipt
end
end T26.Flow
