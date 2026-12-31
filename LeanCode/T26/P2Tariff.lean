module
public import T26.Twin.StarSettle
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

@[expose] public section
set_option maxRecDepth 8192
namespace T26.P2Tariff
open Search Twin.Search Twin.Search.Packed Twin.Search.Packed.Star Net Finset
noncomputable section

def flags (l f g h p : ℕ) := (f ||| g*2)*4 ||| (p+3*h)*16 ||| l
def laneNo (q : ℕ) := q%4
def f4 (q : ℕ) := q/4%2
def f7 (q : ℕ) := q/8%2
def typ (q : ℕ) := q/16%3
def height (q : ℕ) := q/48+4

theorem finite : ∀ (l : Fin 4) (f g : Fin 2) (h : Fin 5) (p : Fin 3),
    let a := flags l f g h p
    a < 256 ∧ laneNo a=l ∧ f4 a=f ∧ f7 a=g ∧ typ a=p ∧ height a=h.val+4 := by
  decide +kernel

theorem decode (t : Tables26) (c w : ℕ) {l f g h : ℕ}
    (hl : l<4) (hf : f≤1) (hg : g≤1) (hb : 4≤h ∧ h≤8) :
    let k := keyCode t l c h f g w
    let a := k%256
    k/256=w ∧ laneNo a=l ∧ f4 a=f ∧ f7 a=g ∧ typ a=location t c ∧ height a=h := by
  have x := finite ⟨l,hl⟩ ⟨f,by omega⟩ ⟨g,by omega⟩ ⟨h-4,by omega⟩ ⟨location t c,by
    have := locRange t c;omega⟩
  let r := flags l f g (h-4) (location t c)
  change r<256 ∧ laneNo r=l ∧ f4 r=f ∧ f7 r=g ∧ typ r=location t c ∧ height r=h-4+4 at x
  have e : keyCode t l c h f g w = w*256 ||| r := by
    unfold r flags keyCode
    rw [Nat.mul_comm (h-4),Nat.or_assoc,Nat.or_assoc,Nat.or_assoc]
  have z : (w*256 ||| r) / 256=w := by
    rw [show 256=2^8 by decide,Nat.or_div_two_pow,Nat.div_eq_of_lt (show r<2^8 by exact x.1),
      Nat.or_zero,Nat.mul_div_cancel _ (by decide)]
  have y : (w*256 ||| r) % 256=r := by
    rw [show 256=2^8 by decide,Nat.or_mod_two_pow,Nat.mod_eq_of_lt (show r<2^8 by exact x.1),
      Nat.mul_mod_left,Nat.zero_or]
  dsimp only
  rw [e,z,y]
  rw [show h-4+4=h by omega] at x
  exact ⟨rfl,x.2⟩
def choices (z f g : ℕ) :=
  if z=0 then [2,3] ++ (if f=1 then [1] else []) ++ (if g=1 then [4,5] else []) else [z]

variable {T : Target} {x f g z n : ℕ}
theorem compatible (b : x<31) (h : Compatible T x z f g) : T.deg x-3 ∈ choices z f g := by
  rcases h with e|⟨rfl,e⟩
  · rw [e]
    unfold choices
    split
    · have := T.degrees x b;omega
    · simp
  · rcases e with e|e|⟨e,rfl⟩|⟨e|e,rfl⟩ <;> simp [choices,e]

/-- Word reading is big-endian in the search key. Expand the low digit first.
The accumulator below p contains only the completed suffix. -/
def visits (f g : ℕ) (accept : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,p,r => accept r
  | n+1,w,p,r => (choices (w%6) f g).all fun j => visits f g accept n (w/6) (p*6) (r+p*j)

theorem arrived {accept : ℕ → Bool} {u a : ℕ → ℕ}
    (b : ∀ i, i<n → u i<31) (h : ∀ i, i<n → Compatible T (u i) (a i) f g)
    {p r : ℕ} (ok : visits f g accept n (numeral a n) p r = true) :
    accept (r+p*numeral (fun i => T.deg (u i)-3) n) = true := by
  induction n generalizing p r with
  | zero => simpa only [visits,numeral,Nat.mul_zero,Nat.add_zero] using ok
  | succ n ih =>
    have ub := b n (by omega)
    have z := h n (by omega)
    have small : a n<6 := by
      have := T.degrees _ ub
      rcases z with t|t
      · omega
      · have := t.1;omega
    have q : numeral a (n+1)/6=numeral a n := by rw [numeral];omega
    have t : numeral a (n+1)%6=a n := by rw [numeral];omega
    rw [visits,t,q,List.all_eq_true] at ok
    have k := ih (fun i hi => b i (by omega)) (fun i hi => h i (by omega)) (ok _ (compatible ub z))
    rw [numeral]
    convert k using 2
    ring

theorem subset_bill {N : ℕ} {u : ℕ → ℕ} {B : ℕ} (full : (∑ i ∈ range N, u i) ≤ B) (pos : 0<B)
    {cs : List ℕ} (nd : cs.Nodup) (bound : ∀ c ∈ cs, c<N)
    {f : ℕ → ℕ} (pay : ∀ c ∈ cs, B*f c ≤ 10000000*u c) : (cs.map f).sum ≤ 10000000 := by
  have t : cs.toFinset ⊆ range N := by
    intro i hi
    exact mem_range.mpr (bound _ (List.mem_toFinset.mp hi))
  apply le_of_mul_le_mul_left _ pos
  rw [← List.sum_toFinset _ nd]
  have z : (∑ i ∈ cs.toFinset, B*f i) ≤ ∑ i ∈ cs.toFinset, 10000000*u i :=
    sum_le_sum (fun i hi => pay i (List.mem_toFinset.mp hi))
  rw [← mul_sum,← mul_sum] at z
  exact z.trans ((Nat.mul_le_mul_left _ ((sum_le_sum_of_subset t).trans full)).trans (mul_comm ..).le)

structure Book where
  B : ℕ → ℕ
  cost : ℕ → ℕ → ℕ → ℕ → ℕ

namespace Book
variable (a : Book) (t : Tables26) (T : Target) (b : Size26) (d : Data26)
def test (q v : ℕ) :=
  let r := q%256
  visits (f4 r) (f7 r)
    (fun w => Nat.ble (a.B (laneNo r)*v) (10000000*a.cost (laneNo r) (typ r) (height r) w))
    (height r) (q/256) 1 0
def entry (i : ℕ) :=
  !d.price.testBit (64*i+63) || a.test (field d.price (64*i) 29) (field d.price (64*i+29) 24)
def check := (List.range b.entries).all (a.entry d)

/-- Actual vertices range up to N. The binary packet retains its 31 slots. -/
def full (N : ℕ) (p : ℕ → ℕ) (l : ℕ) :=
  ∀ i, i < N → ∀ u, Cyclic T i u →
    a.cost l (location t i) (T.deg i) (numeral (fun j => T.deg (u j)-3) (T.deg i)) ≤ p i

variable {a t T b d} {N : ℕ} {p : ℕ → ℕ} {l : ℕ}
theorem matched (ok : a.check b d = true) {q v : ℕ} (pub : published b d q v) :
    a.test q v = true := by
  obtain ⟨i,hi,mark,rfl,rfl⟩ := pub
  have z := List.all_eq_true.mp ok _ (List.mem_range.mpr hi)
  unfold tagged at mark
  simpa only [entry,mark,Bool.not_true,Bool.false_or] using z

theorem dom (ok : a.check b d = true) (hl : l<4) (good : a.full t T N p l)
    (i : ℕ) (hi : i < N) (hi26 : i < 31) (q v : ℕ) (h : allows t T l i q) (e : published b d q v) :
    a.B l * v ≤ 10000000 * p i := by
  obtain ⟨u,z,f,g,cy,bf,bg,H,rfl⟩ := h
  have y := matched ok e
  have x := decode t i (numeral z (T.deg i)) hl bf bg (T.degrees _ hi26)
  dsimp only at x
  obtain ⟨e0,e1,e2,e3,e4,e5⟩ := x
  unfold test at y
  dsimp only at y
  rw [e0,e1,e2,e3,e4,e5] at y
  have z' := arrived cy.1.bound H y
  rw [Nat.one_mul,Nat.zero_add,Nat.ble_eq] at z'
  exact z'.trans (Nat.mul_le_mul_left _ (good i hi u cy))

theorem settle (ok : a.check b d = true)
    (support : ∀ i j, T.adj i j → i < N)
    (inputs : ∀ l, l<4 → 0<a.B l ∧
      ∃ p, a.full t T N p l ∧ (∑ i ∈ range N, p i) ≤ a.B l) :
    Star.PriceOK t T b d := by
  intro l hl cs nd bnd q f z
  obtain ⟨pos,p,full,total⟩ := inputs l hl
  have realVertex (i : ℕ) (hi : i ∈ cs) : i<N := by
    obtain ⟨u,_,_,_,cy,_⟩ := (z i hi).1
    have hu : 0 < T.deg i := lt_of_lt_of_le (by decide : 0<4) (T.degrees _ (bnd i hi)).1
    exact support _ _ ((cy.1.rim (u 0) (cy.1.bound 0 hu)).mpr ⟨0,hu,rfl⟩)
  apply subset_bill total pos nd realVertex
  exact fun i hi => dom ok hl full i (realVertex i hi) (bnd i hi) _ _ (z i hi).1 (z i hi).2
end Book
end
end T26.P2Tariff

-- The local theorem audit includes private lemmas.
