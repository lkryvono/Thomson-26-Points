module
public import T26.Certificates.marked.marked26260N0
public import T26.Certificates.marked.marked26260N4096
public import T26.Certificates.marked.marked26260N8192
public import T26.Certificates.marked.marked26260N12288
public import T26.Certificates.marked.marked26260N16384
public import T26.Certificates.marked.marked26260N20480
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Inventory260
open G16.Zone Track260 G16.Production
theorem marked26 : Zone.Scope (markedPages roll) 0 23069 := (Zone.combine 12288 (Zone.combine 4096 marked26Group0 (Zone.combine 8192 marked26Group4096 marked26Group8192)) (Zone.combine 16384 marked26Group12288 (Zone.combine 20480 marked26Group16384 marked26Group20480)))
