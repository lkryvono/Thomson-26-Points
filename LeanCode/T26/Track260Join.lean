module
public import T26.Certificates.Angles.Angles260OK
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Track260
open G16.Zone G16.Bridge G16.Bridge.Markets G16.Production T26 T26.Axes
def wanted (rows : List Toll.Target) : G16.Bridge.Target := fun l p j k q z J =>
  let r := Nat.blt k j || (Nat.beq k j && Nat.blt q p)
  let w := bif r then query seek l k j z else query seek l j k z
  ∃ t ∈ rows, t.J=J ∧ z<256 ∧ t.u+1=w ∧
    t.p=(bif r then q else p) ∧ t.q=(bif r then p else q) ∧ t.rev=r
theorem matchAll (rows : List Toll.Target) : Ask seek (wanted rows) rows :=
  fun _ _ _ _ _ _ _ _ _ v => v
def supported (r : Files) : Radials := {Radials26P0Pilot.rates with reg:=r}
def issue (b : Pane.Book) (g : G16.Box.Store) (a : Toll.Ledger) : Issue :=
  ⟨Geo260.sheet,b,g,a,2112,23069,2304⟩
variable {b : Pane.Book} {g : G16.Box.Store} {a : Toll.Ledger} {r : Files} {stamp : ℕ → ℕ}
  {l f : ℕ → ℕ → ℕ} {rows : List Toll.Target}
structure Pending (b : Pane.Book) (a : Toll.Ledger) (stamp : ℕ → ℕ)
    (r : Files) (l f : ℕ → ℕ → ℕ) : Prop where
  cover : Covered axis ⟨b,23069,stamp⟩ 0 72900
  marked : Zone.Scope (markedPages ⟨b,23069,stamp⟩) 0 23069
  bought : Zone.Scope (billTest (till l f) ⟨b,23069,stamp⟩ a) 0 2304
  shifts : Zone.Scope (activeShift b) 0 23069
  dues : Equipped limiter track hue Geo260.sheet (supported r)
  tips : ChargedTips limiter hue planes Geo260.sheet (till l f)
theorem dataOK (h : Pending b a stamp r l f) :
    Records track hue planes (supported r) axis (till l f) (issue b g a) stamp limiter := by
  refine ⟨fits l f,⟨rfl,rfl,h.cover,h.marked,h.bought⟩,h.shifts,rfl,rfl,rfl,?_,?_,h.dues,h.tips⟩
  · have u : Zone.Scope (capacity Geo260.sheet (till nil nil)) 0 33 :=
      tested (n:=33) _ rfl (by decide +kernel)
    exact u
  · exact ray
theorem sectors (h : Pending b a stamp r l f)
    (links : Toll.Target.Pass a 48 rows) :
    Sectors (hue.palette track.bin (wanted rows)) ⟨48,rows⟩ (supported r) (issue b g a).stock :=
  (dataOK h).prove (by decide +kernel) bounded (show 48 ≤ 48 by decide +kernel) (matchAll rows) links
theorem wallet (h : Pending b a stamp r l f)
    (links : Toll.Target.Pass a 48 rows)
    (cash : Sound (issue b g a).stock) (paid : Paid (supported r)) : Nonempty X3.Stock :=
  ⟨⟨supported r,(issue b g a).stock,⟨48,rows⟩,paid,cash,(sectors (g:=g) h links).valid⟩⟩
