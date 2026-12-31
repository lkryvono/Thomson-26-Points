module
public import T26.Certificates.Angles.Angles261OK
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Track261
open G16.Zone G16.Bridge G16.Bridge.Markets G16.Production T26 T26.Axes
def wanted (rows : List Toll.Target) : G16.Bridge.Target := fun l p j k q z J =>
  let r := Nat.blt k j || (Nat.beq k j && Nat.blt q p)
  let w := bif r then query seek l k j z else query seek l j k z
  ∃ t ∈ rows, t.J=J ∧ z<256 ∧ t.u+1=w ∧
    t.p=(bif r then q else p) ∧ t.q=(bif r then p else q) ∧ t.rev=r
theorem matchAll (rows : List Toll.Target) : Ask seek (wanted rows) rows :=
  fun _ _ _ _ _ _ _ _ _ v => v
def supported (r : Files) : Radials := {Radials26P1Pilot.rates with reg:=r}
def issue (b : Pane.Book) (g : G16.Box.Store) (a : Toll.Ledger) : Issue :=
  ⟨Geo261.sheet,b,g,a,2013,22605,1024⟩
variable {b : Pane.Book} {g : G16.Box.Store} {a : Toll.Ledger} {r : Files} {stamp : ℕ → ℕ}
  {l f : ℕ → ℕ → ℕ} {rows : List Toll.Target}
structure Pending (b : Pane.Book) (a : Toll.Ledger) (stamp : ℕ → ℕ)
    (r : Files) (l f : ℕ → ℕ → ℕ) : Prop where
  cover : Covered axis ⟨b,22605,stamp⟩ 0 72900
  marked : Zone.Scope (markedPages ⟨b,22605,stamp⟩) 0 22605
  bought : Zone.Scope (billTest (till l f) ⟨b,22605,stamp⟩ a) 0 1024
  shifts : Zone.Scope (activeShift b) 0 22605
  dues : Equipped limiter track hue Geo261.sheet (supported r)
  tips : ChargedTips limiter hue planes Geo261.sheet (till l f)
theorem dataOK (h : Pending b a stamp r l f) :
    Records track hue planes (supported r) axis (till l f) (issue b g a) stamp limiter := by
  refine ⟨fits l f,⟨rfl,rfl,h.cover,h.marked,h.bought⟩,h.shifts,rfl,rfl,rfl,?_,?_,h.dues,h.tips⟩
  · have u : Zone.Scope (capacity Geo261.sheet (till nil nil)) 0 57 :=
      tested (n:=57) _ rfl (by decide +kernel)
    exact u
  · exact ray
theorem sectors (h : Pending b a stamp r l f)
    (links : Toll.Target.Pass a 32 rows) :
    Sectors (hue.palette track.bin (wanted rows)) ⟨32,rows⟩ (supported r) (issue b g a).stock :=
  (dataOK h).prove (by decide +kernel) bounded (show 32 ≤ 48 by decide +kernel) (matchAll rows) links
theorem wallet (h : Pending b a stamp r l f)
    (links : Toll.Target.Pass a 32 rows)
    (cash : Sound (issue b g a).stock) (paid : Paid (supported r)) : Nonempty X3.Stock :=
  ⟨⟨supported r,(issue b g a).stock,⟨32,rows⟩,paid,cash,(sectors (g:=g) h links).valid⟩⟩
