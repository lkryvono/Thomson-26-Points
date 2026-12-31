module
public import T26.Certificates.Ranks.Ranks261AllT0
public import T26.Certificates.Ranks.Ranks261AllT256
public import T26.Certificates.Ranks.Ranks261AllT512
public import T26.Certificates.Ranks.Ranks261AllT768
public import T26.Certificates.Ranks.Ranks261AllT1024
public import T26.Certificates.Ranks.Ranks261AllT1280
public import T26.Certificates.Ranks.Ranks261AllT1536
public import T26.Certificates.Ranks.Ranks261AllT1792
public import T26.Certificates.Ranks.Ranks261AllT2048
public import T26.Certificates.Ranks.Ranks261AllT2304
public import T26.Certificates.Ranks.Ranks261AllT2560
public import T26.Certificates.Ranks.Ranks261AllT2816
public import T26.Certificates.Ranks.Ranks261AllT3072
public import T26.Certificates.Ranks.Ranks261AllT3328
public import T26.Certificates.Ranks.Ranks261AllT3584
public import T26.Certificates.Ranks.Ranks261AllT3840
public import T26.Certificates.Ranks.Ranks261AllT4096
public import T26.Certificates.Ranks.Ranks261AllT4352
public import T26.Certificates.Ranks.Ranks261AllT4608
public import T26.Certificates.Ranks.Ranks261AllT4864
public import T26.Certificates.Ranks.Ranks261AllT5120
public import T26.Certificates.Ranks.Ranks261AllT5376
public import T26.Certificates.Ranks.Ranks261AllT5632
public import T26.Certificates.Ranks.Ranks261AllT5888
public import T26.Certificates.Ranks.Ranks261AllT6144
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Metal261
open X3.Registry
theorem ranked : X3.Registry.Range (X3.Registry.inverse store back) 0 6399 := (X3.Registry.merge 3072 (X3.Registry.merge 1536 (X3.Registry.merge 768 (X3.Registry.merge 256 rankedB0 (X3.Registry.merge 512 rankedB256 rankedB512)) (X3.Registry.merge 1024 rankedB768 (X3.Registry.merge 1280 rankedB1024 rankedB1280))) (X3.Registry.merge 2304 (X3.Registry.merge 1792 rankedB1536 (X3.Registry.merge 2048 rankedB1792 rankedB2048)) (X3.Registry.merge 2560 rankedB2304 (X3.Registry.merge 2816 rankedB2560 rankedB2816)))) (X3.Registry.merge 4608 (X3.Registry.merge 3840 (X3.Registry.merge 3328 rankedB3072 (X3.Registry.merge 3584 rankedB3328 rankedB3584)) (X3.Registry.merge 4096 rankedB3840 (X3.Registry.merge 4352 rankedB4096 rankedB4352))) (X3.Registry.merge 5376 (X3.Registry.merge 4864 rankedB4608 (X3.Registry.merge 5120 rankedB4864 rankedB5120)) (X3.Registry.merge 5888 (X3.Registry.merge 5632 rankedB5376 rankedB5632) (X3.Registry.merge 6144 rankedB5888 rankedB6144)))))
