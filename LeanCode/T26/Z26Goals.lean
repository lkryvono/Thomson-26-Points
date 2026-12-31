module
public import T26.Address26
public import T26.Actual26
@[expose] public section
noncomputable section
namespace G16.Bridge
open T26 T26.Words T26.Face T26.CaseGeometry T26.Assembly T26.Rims T26.Census
open Production
structure Palette where
  bin : ℝ → ℕ
  weight : ℕ → ℕ
  cost : ℕ → ℕ → ℕ → ℤ
  tax : ℕ → ℕ → ℕ → ℕ → ℤ
  transfer : ℕ → ℕ → ℝ → ℝ
  line : ℕ → ℕ → ℕ → ℕ → Prop
  axis : ℕ → ℕ → ℕ → ℕ → Prop
  target : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Prop

def ChargeAt (d : Palette) (a : Charge) (r : ℝ) (i j k o l : ℕ) :=
  d.line i j k l ∧ d.axis i j k o ∧
  a.w = (d.weight l:ℝ)/10000000 ∧ a.mean = 2*Real.pi/((i+4:ℕ):ℝ) ∧
  a.c = (d.cost l j k:ℝ) ∧ 2*a.debit = (d.tax i j k o:ℝ) ∧ a.t = d.transfer i o r

def swap (s : Sector) : Sector := ⟨s.p,s.r,s.v,s.u,s.A,s.C,s.B⟩
def orient (s : Sector) (rev : Bool) := bif rev then swap s else s
/-- Matrix row = s.v (first spoke), column = s.u (second spoke).
o is the opposite vertex on the far side of the rim edge, p precedes
the first spoke and q follows the second in the DP direction. -/
def Call (d : Palette) (s : Sector) (z J : ℕ) :=
  ∃ i j k p q o l m n,
    d.target l p j k q z J ∧ ChargeAt d s.A s.r i j k o l ∧
    ChargeAt d s.B s.u j i k q m ∧ ChargeAt d s.C s.v k i j p n

/-- Produce the physical keys, including both endpoints of all
three axes. The second alternative sorts the two flank labels. -/
structure Sectors (d : Palette) (m : Shelf) (b : Radials) (w : Stock) : Prop where
  valid : m.Valid w
  small : ∀ r, d.bin r < 48
  locate : ∀ {Y : Config} (A : Faceted Y), Actual A → ∀ P : Words.Plan, P.p = (b.T.c b.L).price →
    ∀ i y, A.Edge i y → ∀ rev z J,
    let s := orient (P.face A i y) rev
    Call d s z J → ReadsAt m b w s z J (d.bin s.v) (d.bin s.u) ∨
      ReadsAt m b w (swap s) z J (d.bin s.v) (d.bin s.u)

end G16.Bridge
end
