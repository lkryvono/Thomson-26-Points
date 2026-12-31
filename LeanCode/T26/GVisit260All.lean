module
public import T26.Certificates.GVisit.GVisit260R0
public import T26.Certificates.GVisit.GVisit260R32
public import T26.Certificates.GVisit.GVisit260R64
public import T26.Certificates.GVisit.GVisit260R96
public import T26.Certificates.GVisit.GVisit260R128
public import T26.Certificates.GVisit.GVisit260R160
public import T26.Certificates.GVisit.GVisit260R192
public import T26.Certificates.GVisit.GVisit260R224
public import T26.Certificates.GVisit.GVisit260R256
public import T26.Certificates.GVisit.GVisit260R288
public import T26.Certificates.GVisit.GVisit260R320
public import T26.Certificates.GVisit.GVisit260R352
public import T26.Certificates.GVisit.GVisit260R384
public import T26.Certificates.GVisit.GVisit260R416
public import T26.Certificates.GVisit.GVisit260R448
public import T26.Certificates.GVisit.GVisit260R480
public import T26.Certificates.GVisit.GVisit260R512
public import T26.Certificates.GVisit.GVisit260R544
public import T26.Certificates.GVisit.GVisit260R576
public import T26.Certificates.GVisit.GVisit260R608
public import T26.Certificates.GVisit.GVisit260R640
public import T26.Certificates.GVisit.GVisit260R672
public import T26.Certificates.GVisit.GVisit260R704
public import T26.Certificates.GVisit.GVisit260R736
public import T26.Certificates.GVisit.GVisit260R768
public import T26.Certificates.GVisit.GVisit260R800
public import T26.Certificates.GVisit.GVisit260R832
public import T26.Certificates.GVisit.GVisit260R864
public import T26.Certificates.GVisit.GVisit260R896
public import T26.Certificates.GVisit.GVisit260R928
public import T26.Certificates.GVisit.GVisit260R960
public import T26.Certificates.GVisit.GVisit260R992
public import T26.Certificates.GVisit.GVisit260R1024
public import T26.Certificates.GVisit.GVisit260R1056
public import T26.Certificates.GVisit.GVisit260R1088
public import T26.Certificates.GVisit.GVisit260R1120
public import T26.Certificates.GVisit.GVisit260R1152
public import T26.Certificates.GVisit.GVisit260R1184
public import T26.Certificates.GVisit.GVisit260R1216
public import T26.Certificates.GVisit.GVisit260R1248
public import T26.Certificates.GVisit.GVisit260R1280
public import T26.Certificates.GVisit.GVisit260R1312
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Metal260
theorem visits : X3.Registry.Unit scheme store 0 1332 := (X3.Registry.join 672 (X3.Registry.join 320 (X3.Registry.join 160 (X3.Registry.join 64 (X3.Registry.join 32 block0 block32) (X3.Registry.join 96 block64 (X3.Registry.join 128 block96 block128))) (X3.Registry.join 224 (X3.Registry.join 192 block160 block192) (X3.Registry.join 256 block224 (X3.Registry.join 288 block256 block288)))) (X3.Registry.join 480 (X3.Registry.join 384 (X3.Registry.join 352 block320 block352) (X3.Registry.join 416 block384 (X3.Registry.join 448 block416 block448))) (X3.Registry.join 576 (X3.Registry.join 512 block480 (X3.Registry.join 544 block512 block544)) (X3.Registry.join 608 block576 (X3.Registry.join 640 block608 block640))))) (X3.Registry.join 992 (X3.Registry.join 832 (X3.Registry.join 736 (X3.Registry.join 704 block672 block704) (X3.Registry.join 768 block736 (X3.Registry.join 800 block768 block800))) (X3.Registry.join 896 (X3.Registry.join 864 block832 block864) (X3.Registry.join 928 block896 (X3.Registry.join 960 block928 block960)))) (X3.Registry.join 1152 (X3.Registry.join 1056 (X3.Registry.join 1024 block992 block1024) (X3.Registry.join 1088 block1056 (X3.Registry.join 1120 block1088 block1120))) (X3.Registry.join 1248 (X3.Registry.join 1184 block1152 (X3.Registry.join 1216 block1184 block1216)) (X3.Registry.join 1280 block1248 (X3.Registry.join 1312 block1280 block1312))))))
