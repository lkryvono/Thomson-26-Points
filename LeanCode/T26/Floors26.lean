module
public import T26.Flow26
@[expose] public section
open Finset T26.Flow
namespace T26.Market
noncomputable section
set_option maxHeartbeats 2400000
structure Plan where
  diff : ℤ
  base : ℕ → ℤ
  shift : ℕ → ℤ
  patch : Transfer
  plain : Bool
  counts : ℕ → ℕ
  l : ℤ
  b : ℤ
def Plan.baseline (d : Plan) := ∑ i ∈ range d.patch.K, d.base i * (d.counts i:ℤ)
def Plan.due (d : Plan) := ∑ i ∈ range d.patch.K, d.shift i * (d.counts i:ℤ)
def Plan.check (d : Plan) := decide
  (d.l = -((d.diff + 2*d.baseline)/20) ∧ d.b = d.l - d.due)
structure Page where
  tape : ℕ
  length : ℕ
namespace Page
variable (p : Page)
def word (j : ℕ) := Nat.shiftRight p.tape (224*j)
def read (r a w : ℕ) := Nat.land (Nat.shiftRight r a) (2^w-1)
def h (j : ℕ) := read (p.word j) 0 4
def u (j k : ℕ) := read (p.word j) (4+4*k) 4
def score (j : ℕ) := (read (p.word j) 36 48:ℤ) - 2^46
def raw (j : ℕ) := (read (p.word j) 84 48:ℤ) - 2^45
def fee (j : ℕ) := read (p.word j) 132 48
def idx (j : ℕ) := read (p.word j) 180 32
def test (d : Plan) (j : ℕ) :=
  let c := p.h j-4
  let z := if d.plain then 0 else d.patch.rim c (p.h j) (p.u j)
  decide ((p.raw j:ℤ) ≤ (p.score j-d.base c)/10 ∧
    (p.fee j:ℤ)+d.shift c ≤ (p.score j-d.base c)/10+z)
def check (d : Plan) := (List.range p.length).all (p.test d)
theorem bound (d : Plan) (ok : p.check d = true) {j : ℕ} (hj : j<p.length) :
    let c := p.h j-4
    (p.raw j:ℤ) ≤ (p.score j-d.base c)/10 ∧
    (p.fee j:ℤ)+d.shift c ≤ (p.score j-d.base c)/10+
      (if d.plain then 0 else d.patch.rim c (p.h j) (p.u j)) := by
  simp only [check,List.all_eq_true,List.mem_range,test,decide_eq_true_eq] at ok
  exact ok j hj
end Page
-- No row can survive a negative corrected budget.
theorem excluded {d : Plan} (ok : d.check = true) (neg : d.b < 0)
    (r : Receipt 26) (start : r.src.diff = d.diff)
    (matchesBase : (∑ i ∈ range 26, r.base i) = d.baseline)
    (low : ℕ → ℤ) (due : (∑ i ∈ range 26, low i) = d.due)
    (floor : ∀ i, i<26 → low i ≤ r.raw i + r.fee i) : False := by
  have x := sum_le_sum (s:=range 26) fun i hi => floor i (mem_range.mp hi)
  rw [due,sum_add_distrib] at x
  have t := add_le_add r.price r.balance
  rw [Receipt.budget, start,matchesBase] at t
  simp only [Plan.check,decide_eq_true_eq] at ok
  omega
end
end T26.Market
