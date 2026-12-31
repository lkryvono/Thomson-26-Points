module
public import T26.Flow26
public import T26.Pilot.Join
public import T26.Twin.Pilot.Join
@[expose] public section
open Finset T26 T26.Flow T26.Search
namespace T26.Contracts
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
-- Root averaging uses multiples of 840, the lcm of 1,...,8. The zero
-- lane has the same contract with all costs zero and a positive budget.
structure Lane (B : ℕ) where
  r : Receipt 26
  weight : ℤ
  pos : 0 ≤ weight
  low : ℕ → ℤ
  move : ℕ → ℤ
  conserve : (∑ i ∈ range 26, move i) ≤ 0
  cost : ℕ → ℕ
  floor : ∀ i, i<26 → (cost i:ℤ) ≤ weight*(r.raw i+r.fee i-low i)+move i
  bill : weight*(r.budget - (∑ i ∈ range 26, low i)) ≤ (B:ℤ)
theorem Lane.sum {B} (x : Lane B) : ∑ i ∈ range 26, x.cost i ≤ B := by
  have t := sum_le_sum (s:=range 26) fun i hi => x.floor i (mem_range.mp hi)
  rw [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_add_distrib] at t
  have u := add_le_add x.r.price x.r.balance
  rw [add_zero] at u
  have z := mul_le_mul_of_nonneg_left (sub_le_sub u (le_refl (∑ i ∈ range 26, x.low i))) x.pos
  have m := t.trans (add_le_add (z.trans x.bill) x.conserve)
  rw [add_zero] at m
  exact_mod_cast m

-- Repeated face keys are paid with their multiplicity.
structure Faces (admit : ℕ → List ℕ → Prop) (printed : P.Entry) (b d : ℕ) where
  pay : ℕ → ℕ
  entry : ∀ k v, printed k v → v ≤ pay k
  bound : ∀ t ks, admit t ks → ks.length ≤ 58 →
    t + (ks.map pay).sum ≤ b + d*ks.length
theorem Faces.ok {a p b d} (x : Faces a p b d) : P.TableOK a p b d := by
  intro t l ha hlen h
  have u := x.bound t _ ha (by simpa using hlen)
  rw [List.length_map] at u
  refine le_trans (Nat.add_le_add_left ?_ t) u
  clear ha u hlen
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (x.entry _ _ (h a (by simp))) (ih (fun q m => h q (by simp [m])))

def profiles : List Tables26 := [
  ⟨0,12,14,0,0⟩,
  ⟨1,10,15,0,0⟩,
  ⟨2,8,16,0,0⟩,
  ⟨3,6,17,0,0⟩,
  ⟨4,4,18,0,0⟩,
  ⟨5,2,19,0,0⟩,
  ⟨6,0,20,0,0⟩,
  ⟨0,13,12,1,0⟩,
  ⟨1,11,13,1,0⟩,
  ⟨2,9,14,1,0⟩,
  ⟨3,7,15,1,0⟩,
  ⟨4,5,16,1,0⟩,
  ⟨5,3,17,1,0⟩,
  ⟨6,1,18,1,0⟩,
  ⟨0,14,10,2,0⟩,
  ⟨1,12,11,2,0⟩,
  ⟨2,10,12,2,0⟩,
  ⟨3,8,13,2,0⟩,
  ⟨4,6,14,2,0⟩,
  ⟨5,4,15,2,0⟩,
  ⟨6,2,16,2,0⟩,
  ⟨7,0,17,2,0⟩,
  ⟨0,15,8,3,0⟩,
  ⟨1,13,9,3,0⟩,
  ⟨2,11,10,3,0⟩,
  ⟨3,9,11,3,0⟩,
  ⟨4,7,12,3,0⟩,
  ⟨5,5,13,3,0⟩,
  ⟨6,3,14,3,0⟩,
  ⟨7,1,15,3,0⟩,
  ⟨0,16,6,4,0⟩,
  ⟨1,14,7,4,0⟩,
  ⟨2,12,8,4,0⟩,
  ⟨3,10,9,4,0⟩,
  ⟨4,8,10,4,0⟩,
  ⟨5,6,11,4,0⟩,
  ⟨6,4,12,4,0⟩,
  ⟨0,17,4,5,0⟩,
  ⟨1,15,5,5,0⟩,
  ⟨2,13,6,5,0⟩,
  ⟨3,11,7,5,0⟩,
  ⟨4,9,8,5,0⟩,
  ⟨5,7,9,5,0⟩,
  ⟨6,5,10,5,0⟩,
  ⟨0,18,2,6,0⟩,
  ⟨1,16,3,6,0⟩,
  ⟨2,14,4,6,0⟩,
  ⟨3,12,5,6,0⟩,
  ⟨4,10,6,6,0⟩,
  ⟨0,14,11,0,1⟩,
  ⟨1,12,12,0,1⟩,
  ⟨2,10,13,0,1⟩,
  ⟨3,8,14,0,1⟩,
  ⟨4,6,15,0,1⟩,
  ⟨5,4,16,0,1⟩,
  ⟨6,2,17,0,1⟩,
  ⟨0,15,9,1,1⟩,
  ⟨1,13,10,1,1⟩,
  ⟨2,11,11,1,1⟩,
  ⟨3,9,12,1,1⟩,
  ⟨4,7,13,1,1⟩,
  ⟨5,5,14,1,1⟩,
  ⟨6,3,15,1,1⟩,
  ⟨0,16,7,2,1⟩,
  ⟨1,14,8,2,1⟩,
  ⟨2,12,9,2,1⟩,
  ⟨3,10,10,2,1⟩,
  ⟨4,8,11,2,1⟩,
  ⟨5,6,12,2,1⟩,
  ⟨0,17,5,3,1⟩,
  ⟨1,15,6,3,1⟩,
  ⟨2,13,7,3,1⟩,
  ⟨0,16,8,0,2⟩,
  ⟨1,14,9,0,2⟩,
  ⟨2,12,10,0,2⟩,
  ⟨3,10,11,0,2⟩,
  ⟨4,8,12,0,2⟩,
  ⟨5,6,13,0,2⟩,
  ⟨6,4,14,0,2⟩]
theorem count : profiles.length = 79 := by decide +kernel

namespace Fast
open T26.Search.Packed T26.Search.Packed.Pilot T26.Search.Packed.Wild T26.P01Tariff
structure Cert (t : Tables26) (T : Target) (o : Offer) where
  book : Book
  rows : book.check (size o.nstars) (data o.stars) = true
  support : ∀ i j, T.adj i j → i < 26
  positive : ∀ l, l < 4 → 0 < book.B l
  invoice : ∀ l, l < 4 → T26.Contracts.Lane (book.B l)
  prices : ∀ l (hl : l < 4), book.full t T 26 (invoice l hl).cost l
  faces : Faces (admissible t T o.cost) (printed o.faces o.nfaces) o.cost.base o.cost.stride
theorem stars {t T o} (x : Cert t T o) :
    Star.PriceOK t T (size o.nstars) (data o.stars) :=
  Book.settle x.rows x.support (fun l hl =>
    ⟨x.positive l hl,(x.invoice l hl).cost,x.prices l hl,(x.invoice l hl).sum⟩)
def Data (t : Tables26) (Ω : T26.Search.Packed.Family) (o : Offer) :=
  ∀ T v, Ω T v → Proper T t v → Nonempty (Cert t T o)
theorem accepted {t Ω o} (h : Data t Ω o) : P13 t Ω o ∧ P16 t Ω o := by
  constructor
  · intro T v a b
    exact stars (h T v a b).some
  · intro T v a b
    exact (h T v a b).some.faces.ok
end Fast

namespace TwinRoute
open T26.Twin.Search.Packed T26.Twin.Search.Packed.Pilot T26.Twin.Search.Packed.Wild T26.P2Tariff
structure Cert (t : Tables26) (T : Target) (o : Offer) where
  book : Book
  rows : book.check (size o.nstars) (data o.stars) = true
  support : ∀ i j, T.adj i j → i < 26
  positive : ∀ l, l < 4 → 0 < book.B l
  invoice : ∀ l, l < 4 → T26.Contracts.Lane (book.B l)
  prices : ∀ l (hl : l < 4), book.full t T 26 (invoice l hl).cost l
  faces : Faces (admissible t T o.cost) (printed o.faces o.nfaces) o.cost.base o.cost.stride
theorem stars {t T o} (x : Cert t T o) :
    Star.PriceOK t T (size o.nstars) (data o.stars) :=
  Book.settle x.rows x.support (fun l hl =>
    ⟨x.positive l hl,(x.invoice l hl).cost,x.prices l hl,(x.invoice l hl).sum⟩)
def Data (t : Tables26) (Ω : T26.Search.Packed.Family) (o : Offer) :=
  ∀ T v, Ω T v → Proper T t v → Nonempty (Cert t T o)
theorem accepted {t Ω o} (h : Data t Ω o) : P13 t Ω o ∧ P16 t Ω o := by
  constructor
  · intro T v a b
    exact stars (h T v a b).some
  · intro T v a b
    exact (h T v a b).some.faces.ok
end TwinRoute

abbrev Quick := T26.Search.Packed.Pilot.Offer
abbrev Double := T26.Twin.Search.Packed.Pilot.Offer
def Invoices (Ω : T26.Search.Packed.Family) (p : Tables26 → List Quick) (q : Tables26 → List Double) :=
  (∀ t ∈ profiles, t.d8 ≤ 1 → ∀ o ∈ p t, Fast.Data t Ω o) ∧
  (∀ t ∈ profiles, t.d8 = 2 → ∀ o ∈ q t, TwinRoute.Data t Ω o)
def Paid (Ω : T26.Search.Packed.Family) (p : Tables26 → List Quick) (q : Tables26 → List Double) :=
  (∀ t ∈ profiles, t.d8 ≤ 1 → ∀ o ∈ p t,
    Packed.Pilot.P13 t Ω o ∧ Packed.Pilot.P16 t Ω o) ∧
  (∀ t ∈ profiles, t.d8 = 2 → ∀ o ∈ q t,
    T26.Twin.Search.Packed.Pilot.P13 t Ω o ∧ T26.Twin.Search.Packed.Pilot.P16 t Ω o)
theorem settle {Ω p q} (b : Invoices Ω p q) : Paid Ω p q :=
  ⟨fun t m k o h => Fast.accepted (b.1 t m k o h),
    fun t m k o h => TwinRoute.accepted (b.2 t m k o h)⟩
theorem exclude26 {deg : ℕ → ℕ} (d : Receipt 26)
    (budget : d.budget ≤ 5318209549)
    (floor : ∀ i, i<26 → P2Tariff.bill26.rate (deg i) ≤ d.raw i+d.fee i)
    (bounds : ∀ i, i<26 → 4 ≤ deg i ∧ deg i ≤ 8)
    (euler : (∑ i ∈ range 26, deg i) = 144) :
    (range 26 |>.filter fun i => 8 ≤ deg i).card ≤ 2 :=
  P2Tariff.exclude26 ⟨d.account,budget,floor⟩ bounds euler
end
end T26.Contracts
