module
public import T26.marked26All260
public import T26.moves26All260
public import T26.bought26All260
public import T26.dues26All260
public import T26.tips26All260
public import T26.Verges260
public import T26.FullMatrix260
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Inventory260
open G16.Zone Track260 G16.Production
open Geo260
theorem evidence : Pending book ledger stamp Radials26P0.reg fee0 fee1 :=
  ⟨total,marked26,bought26,moves26,dues26,tips26⟩
def cash : X3.Stock := ⟨Radials26P0.rates,stock,shelf,Radials26P0.paid,sound,links⟩
theorem ready : Bridge.Sectors (hue.palette track.bin (wanted shelf.targets)) shelf Radials26P0.rates stock :=
  sectors (g:=master) evidence links
