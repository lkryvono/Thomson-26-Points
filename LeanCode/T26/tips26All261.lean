module
public import T26.Certificates.tips.tips26261N0
public import T26.Certificates.tips.tips26261N1
public import T26.Certificates.tips.tips26261N2
public import T26.Certificates.tips.tips26261N3
public import T26.Certificates.tips.tips26261N4
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Inventory261
open G16.Zone Track261 G16.Production
theorem tips26 : Zone.Scope (many 5 (allLegs limiter hue planes Geo261.sheet source)) 0 5 := (Zone.combine 2 (Zone.combine 1 tips26Group0 tips26Group1) (Zone.combine 3 tips26Group2 (Zone.combine 4 tips26Group3 tips26Group4)))
