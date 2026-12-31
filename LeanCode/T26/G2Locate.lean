module
public import T26.G2Pricing
@[expose] public section
noncomputable section
namespace X3.Registry
open T26 T26.Search T26.Market
set_option Elab.async false
set_option maxRecDepth 18000

/-- The binary search written into the small price books, one block of at most 128 records. -/
def seek (d i : ℕ) : ℕ → ℕ → ℕ → ℕ
 | 0, _, _ => 0
 | k+1, l, u =>
   let m := (l+u)/2
   let x := Nat.shiftRight d (96*m)
   let r := Nat.land x 4294967295
   bif Nat.beq i r then Nat.land (Nat.shiftRight x 32) 18446744073709551615
   else bif Nat.blt i r then seek d i k l m else seek d i k (m+1) u
def slots (d : ℕ) : Data := fun a => Nat.shiftRight d (96*a)

/-- A search returns 0 or a record that carries the wanted key. -/
theorem seek_found (d i n : ℕ) : ∀ k l u, l ≤ n+1 → u ≤ n →
    seek d i k l u = 0 ∨ ∃ a, a < n+1 ∧ seek d i k l u = quote (slots d) a i := by
  intro k
  induction k with
  | zero => intro l u _ _; exact Or.inl rfl
  | succ k ih =>
    intro l u hl hu
    have hm : (l+u)/2 < n+1 := by omega
    unfold seek
    dsimp only
    cases e : Nat.beq i (Nat.land (Nat.shiftRight d (96*((l+u)/2))) 4294967295)
    · cases Nat.blt i (Nat.land (Nat.shiftRight d (96*((l+u)/2))) 4294967295)
      · exact ih _ _ (by omega) hu
      · exact ih _ _ hl (by omega)
    · refine Or.inr ⟨(l+u)/2, hm, ?_⟩
      rw [Nat.beq_eq] at e
      have f : Nat.beq (Nat.land (Nat.shiftRight d (96*((l+u)/2))) 4294967295) i = true := by
        rw [Nat.beq_eq]; exact e.symm
      unfold quote slots
      dsimp only
      rw [f]
      rfl

theorem located {t back pay} (d n : ℕ) (s : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (same : ∀ d i k l u, s d i k l u = seek d i k l u)
    (ok : Range (verify t back pay (slots d)) 0 (n+1)) (i : ℕ) :
    s d i 8 0 n ≤ ceiling t back pay i := by
  rw [same]
  rcases seek_found d i n 8 0 n (by omega) le_rfl with h|⟨a,ha,h⟩
  · rw [h]; exact Nat.zero_le _
  · rw [h]
    have v := ok a (Nat.zero_le _) ha
    simp only [verify,Bool.or_eq_true,Nat.beq_eq,decide_eq_true_eq] at v
    unfold quote
    dsimp only
    cases e : Nat.beq (Nat.land (slots d a) 4294967295) i
    · exact Nat.zero_le _
    · rw [Nat.beq_eq] at e
      rw [e] at v
      exact v.elim (fun h => h.trans_le (Nat.zero_le _)) id

theorem pick (c : Bool) {a b x : ℕ} (u : a ≤ x) (v : b ≤ x) : (bif c then a else b) ≤ x := by
  cases c
  · exact v
  · exact u
