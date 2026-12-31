module
public import T26.Contracts26
@[expose] public section
open T26
namespace T26.Warehouse
noncomputable section
structure Store where
  n : ℕ
  code : ℕ → ℕ
def Store.q (d : Store) (i : ℕ) := Nat.land (d.code i) 536870911
def Store.v (d : Store) (i : ℕ) := Nat.land (Nat.shiftRight (d.code i) 29) 16777215
def Slice (p : ℕ → Bool) (a b : ℕ) := ∀ i, a ≤ i → i < b → p i = true
theorem test (p : ℕ → Bool) (a n : ℕ)
    (ok : (List.range n).all (fun i => p (a+i)) = true) : Slice p a (a+n) := by
  intro i lo hi
  have t := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  rwa [show a+(i-a)=i by omega] at t
theorem join {p : ℕ → Bool} {a b : ℕ} (m : ℕ) (u : Slice p a m) (v : Slice p m b) : Slice p a b := by
  intro i l h
  by_cases z : i < m
  · exact u i l z
  · exact v i (by omega) h

namespace P01
open T26.P01Tariff T26.Search
def paid (d : Store) (b : Book) (i : ℕ) := b.test (d.q i) (d.v i)
def pass (d : Store) (p addr i : ℕ) :=
  let j := field addr (32*i) 32
  !p.testBit (64*i+63) || (Nat.blt j d.n &&
    Nat.beq (field p (64*i) 29) (d.q j) && Nat.beq (field p (64*i+29) 24) (d.v j))
theorem reuse {b : Book} {a : Size26} {w : Data26} {d : Store} {addr : ℕ}
    (h : Slice (paid d b) 0 d.n) (r : Slice (pass d w.price addr) 0 a.entries) :
    b.check a w = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have z := r i (Nat.zero_le _) (List.mem_range.mp hi)
  simp only [pass,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at z
  unfold Book.entry
  rw [Bool.or_eq_true]
  rcases z with v|⟨⟨lt,q⟩,f⟩
  · exact Or.inl v
  · right
    rw [q,f]
    exact h _ (Nat.zero_le _) lt
end P01

namespace P2
open T26.P2Tariff T26.Twin.Search
def paid (d : Store) (b : Book) (i : ℕ) := b.test (d.q i) (d.v i)
def pass (d : Store) (p addr i : ℕ) :=
  let j := field addr (32*i) 32
  !p.testBit (64*i+63) || (Nat.blt j d.n &&
    Nat.beq (field p (64*i) 29) (d.q j) && Nat.beq (field p (64*i+29) 24) (d.v j))
theorem reuse {b : Book} {a : Size26} {w : Data26} {d : Store} {addr : ℕ}
    (h : Slice (paid d b) 0 d.n) (r : Slice (pass d w.price addr) 0 a.entries) :
    b.check a w = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have z := r i (Nat.zero_le _) (List.mem_range.mp hi)
  simp only [pass,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq] at z
  unfold Book.entry
  rw [Bool.or_eq_true]
  rcases z with v|⟨⟨lt,q⟩,f⟩
  · exact Or.inl v
  · right
    rw [q,f]
    exact h _ (Nat.zero_le _) lt
end P2
end
end T26.Warehouse
