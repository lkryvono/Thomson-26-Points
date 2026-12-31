module
meta import T26Reader
public import T26.Twin.Labels

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 850000
namespace T26.Twin.Search.Packed
namespace Visit
variable {T : Target} {t : Tables26} {d : Edit} {v : View} {i j a b l r c h : Nat}
variable (f : Visit d i t v T a b l r c h)
include f

theorem capTruth (fin : Finished T v a b l r c h)
    (caps : CapInside (payload d.s i) v) (used : j<size v c)
    (unset : assigned T i (size v c) (d.finish t) j=0)
    (set : bit (d.ceiling t) i j=true) : T.deg j≤6 := by
  have p := f.inputPass fin
  have j31 := Nat.lt_of_lt_of_le used f.sizeLe
  have j32 : j<32 := by omega
  have orig := p.finish.original _ j32 ((pendingLabel p.finish.labels f.sizeLe used).mp unset)
  obtain ⟨_,unlab,_⟩ := (f.initialRem j31).mp orig
  have jn := Nat.lt_of_lt_of_le used f.sizeN
  rw [Edit.ceiling,andBit,orBit,cutBit,andBit,Bool.eq_false_iff,Ne,orBit,
    atFree f.valid f.hi f.occ f.real.size f.prof (by decide : 4≤7) (by decide) j32,
    atFree f.valid f.hi f.occ f.real.size f.prof (by decide : 4≤8) (by decide) j32] at set
  rcases set.1 with prior|new
  · have old : test (payload d.s i .cap6) j := ⟨j32,prior⟩
    have jn : j<v.n := Nat.lt_of_not_ge (fun ge => caps j j31 ge old)
    rcases f.valid.residual _ jn unlab with ⟨_,cap⟩|⟨no,_⟩
    · exact Nat.le_trans (f.real.bounded jn).2 (Nat.le_of_eq cap)
    · contradiction
  · have avail := f.real.openLab jn (.inr unlab)
    have bd := (T.degrees _ j31).2
    by_cases q : T.deg j=7
    · exact False.elim (new.2 (.inl (q ▸ avail)))
    by_cases q8 : T.deg j=8
    · exact False.elim (new.2 (.inr (q8 ▸ avail)))
    omega

theorem capEight (fin : Finished T v a b l r c h) (used : j<size v c)
    (unset : assigned T i (size v c) (d.finish t) j=0)
    (high : T.deg j=8) : bit (d.ceiling8 t) i j=true := by
  have p := f.inputPass fin
  have j31 := Nat.lt_of_lt_of_le used f.sizeLe
  have j32 : j<32 := by omega
  have rem := (pendingLabel p.finish.labels f.sizeLe used).mp unset
  obtain ⟨_,unlab,_⟩ := (f.initialRem j31).mp (p.finish.original _ j32 rem)
  rw [Edit.ceiling8,andBit,orBit,andBit,andBit,f.picked _ j32,f.fresh j32,
    atFree f.valid f.hi f.occ f.real.size f.prof (by decide : 4≤8) (by decide) j32]
  refine ⟨?_,rem⟩
  by_cases old : j<v.n
  · have bd := (f.real.bounded old).2
    rcases f.valid.residual j old unlab with ⟨_,e⟩|⟨_,e⟩
    · omega
    split at e
    next yes =>
      change bit d.s.q30 i (j%32) = true at yes
      rw [Nat.mod_eq_of_lt j32] at yes
      exact .inl yes
    next => omega
  · have z := f.born used old
    have av := f.real.openLab (Nat.lt_of_lt_of_le used f.sizeN) (.inr unlab)
    exact .inr ⟨⟨z.1.symm,z.2.1⟩,high ▸ av⟩

theorem assignedUpper (fin : Finished T v a b l r c h)
    (caps : CapInside (payload d.s i) v) (used : j<size v c) :
    T.deg j ≤ ceilingAt (assigned T i (size v c) (d.finish t)) i (d.ceiling t) (d.ceiling8 t) j := by
  let lab := assigned T i (size v c) (d.finish t)
  rw [ceilingAt]
  split
  next q =>
    split
    next yes => exact f.capTruth fin caps used q yes
    next no =>
      have bd := (T.degrees _ (Nat.lt_of_lt_of_le used f.sizeLe)).2
      split
      · exact bd
      next h => have ne : T.deg j≠8 := fun e => h (f.capEight fin used q e)
                omega
  next q => exact Nat.le_of_eq ((truthful _ _ _ _ _ q).2.symm)

theorem noSpare (fin : Finished T v a b l r c h) (hj : j<31) (no : size v c≤j) :
    bit (d.ceiling t) i j=false := by
  rw [Edit.ceiling,Bool.eq_false_iff,Ne,andBit]
  exact fun q => (Nat.not_lt_of_ge no) ((((f.inputPass fin).finish.labels.pending j (by omega)).mp q.2).1)
end Visit
end T26.Twin.Search.Packed
