module
public import T26.Certificates.Ranks.Ranks260AllT0
public import T26.Certificates.Ranks.Ranks260AllT256
public import T26.Certificates.Ranks.Ranks260AllT512
public import T26.Certificates.Ranks.Ranks260AllT768
public import T26.Certificates.Ranks.Ranks260AllT1024
public import T26.Certificates.Ranks.Ranks260AllT1280
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Metal260
open X3.Registry
theorem ranked : X3.Registry.Range (X3.Registry.inverse store back) 0 1332 := (X3.Registry.merge 768 (X3.Registry.merge 256 rankedB0 (X3.Registry.merge 512 rankedB256 rankedB512)) (X3.Registry.merge 1024 rankedB768 (X3.Registry.merge 1280 rankedB1024 rankedB1280)))
