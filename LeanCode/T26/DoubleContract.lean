module
public import T26.Scheme26
public import T26.Twin.OptBill

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
open T26.Search
namespace T26.Twin.Search.Packed.Wild.Settle
open Finset
noncomputable section

abbrev B := T26.Gauge.B
abbrev G := T26.Gauge.G
def allows (x a : ℕ) := x=a ∨ x=6 ∧ (a=2 ∨ a=3)

def Fits (x a : ℕ) :=
  if x=49 then a=14 ∨ a=21
  else x<49 ∧ allows (x/7) (a/6) ∧ allows (x%7) (a%6)

def index (i j : ℕ) := max i j * (max i j + 1) / 2 + min i j
def slope (_ _ _ _ : ℕ) : ℤ := 0
def shift (u v a b t : ℕ) : ℤ := slope u v a t - slope v u b t
def corr (x i j k : ℕ) : ℤ :=
  if x=49 then 0 else shift (x/7) (x%7) (i/6) (i%6) (index (j/6) (k/6))

def Good (stride key fee : ℕ) : Prop :=
  ∀ x y z, x≤y → y≤z → z<50 → rank 6 ⟨x,y,z⟩=key →
  ∀ a b c, a<36 → b<36 → c<36 → Fits x a → Fits y b → Fits z c →
  2000*((fee:ℤ)-stride) + B (a/6)+B (b/6)+B (c/6) ≤ Fold26.sample.raw a b c + Fold26.add +
    2000*(corr x a b c + corr y b c a + corr z c a b)

structure Pay (t : Tables26) (r : Rates) (entries : P.Entry) : Prop where
  root : ∑ g ∈ range 5, (classCount t (g+4):ℤ)*(3903716000-G g) ≤ 2000*(r.base:ℤ)
  rate : ∀ g < 5, ∀ i < 6, 2000*(price r g i : ℤ)-3903716000+G g ≤ ((g:ℤ)+4)*B i + Fold26.q i
  line : ∀ k f, entries k f → Good r.stride k f

end
end T26.Twin.Search.Packed.Wild.Settle
