module
public import T26.Certificates.moves.moves26261N0
public import T26.Certificates.moves.moves26261N4096
public import T26.Certificates.moves.moves26261N8192
public import T26.Certificates.moves.moves26261N12288
public import T26.Certificates.moves.moves26261N16384
public import T26.Certificates.moves.moves26261N20480
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Inventory261
open G16.Zone Track261 G16.Production
theorem moves26 : Zone.Scope (activeShift book) 0 22605 := (Zone.combine 12288 (Zone.combine 4096 moves26Group0 (Zone.combine 8192 moves26Group4096 moves26Group8192)) (Zone.combine 16384 moves26Group12288 (Zone.combine 20480 moves26Group16384 moves26Group20480)))
