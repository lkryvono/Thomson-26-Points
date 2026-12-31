module
public import T26.marked26All261
public import T26.moves26All261
public import T26.bought26All261
public import T26.dues26All261
public import T26.tips26All261
public import T26.Verges261
public import T26.FullMatrix261
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Inventory261
open G16.Zone Track261 G16.Production
open Geo261
theorem evidence : Pending book ledger stamp Radials26P1.reg fee0 fee1 :=
  ⟨total,marked26,bought26,moves26,dues26,tips26⟩
def cash : X3.Stock := ⟨Radials26P1.rates,stock,shelf,Radials26P1.paid,sound,links⟩
theorem ready : Bridge.Sectors (hue.palette track.bin (wanted shelf.targets)) shelf Radials26P1.rates stock :=
  sectors (g:=master) evidence links
