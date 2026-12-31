module
public import T26.Certificates.tips.tips26260N0
public import T26.Certificates.tips.tips26260N1
public import T26.Certificates.tips.tips26260N2
public import T26.Certificates.tips.tips26260N3
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Inventory260
open G16.Zone Track260 G16.Production
theorem tips26 : Zone.Scope (many 4 (allLegs limiter hue planes Geo260.sheet source)) 0 4 := (Zone.combine 2 (Zone.combine 1 tips26Group0 tips26Group1) (Zone.combine 3 tips26Group2 tips26Group3))
