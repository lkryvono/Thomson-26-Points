module
public import T26.Certificates.QuadK.QuadK0_0
public import T26.Certificates.QuadK.QuadK0_1
public import T26.Certificates.QuadK.QuadK0_2
public import T26.Certificates.QuadK.QuadK0_3
public import T26.Certificates.QuadK.QuadK0_4
public import T26.Certificates.QuadK.QuadK0_5
public import T26.Certificates.QuadK.QuadK0_6
public import T26.Certificates.QuadK.QuadK0_7
public import T26.Certificates.QuadK.QuadK0_8
public import T26.Certificates.QuadK.QuadK0_9
public import T26.Certificates.QuadK.QuadK0_10
public import T26.Certificates.QuadK.QuadK0_11

@[expose] public section

namespace T26.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem covered0 : Covered kind0 :=
  on_bands (fun a => ∀ b ∈ bands, BatchOK kind0 a b)
    (on_bands (BatchOK kind0 band0) row0_0_0 row0_0_1 row0_0_2 row0_0_3 row0_0_4 row0_0_5 row0_0_6 row0_0_7 row0_0_8 row0_0_9 row0_0_10 row0_0_11)
    (on_bands (BatchOK kind0 band1) row0_1_0 row0_1_1 row0_1_2 row0_1_3 row0_1_4 row0_1_5 row0_1_6 row0_1_7 row0_1_8 row0_1_9 row0_1_10 row0_1_11)
    (on_bands (BatchOK kind0 band2) row0_2_0 row0_2_1 row0_2_2 row0_2_3 row0_2_4 row0_2_5 row0_2_6 row0_2_7 row0_2_8 row0_2_9 row0_2_10 row0_2_11)
    (on_bands (BatchOK kind0 band3) row0_3_0 row0_3_1 row0_3_2 row0_3_3 row0_3_4 row0_3_5 row0_3_6 row0_3_7 row0_3_8 row0_3_9 row0_3_10 row0_3_11)
    (on_bands (BatchOK kind0 band4) row0_4_0 row0_4_1 row0_4_2 row0_4_3 row0_4_4 row0_4_5 row0_4_6 row0_4_7 row0_4_8 row0_4_9 row0_4_10 row0_4_11)
    (on_bands (BatchOK kind0 band5) row0_5_0 row0_5_1 row0_5_2 row0_5_3 row0_5_4 row0_5_5 row0_5_6 row0_5_7 row0_5_8 row0_5_9 row0_5_10 row0_5_11)
    (on_bands (BatchOK kind0 band6) row0_6_0 row0_6_1 row0_6_2 row0_6_3 row0_6_4 row0_6_5 row0_6_6 row0_6_7 row0_6_8 row0_6_9 row0_6_10 row0_6_11)
    (on_bands (BatchOK kind0 band7) row0_7_0 row0_7_1 row0_7_2 row0_7_3 row0_7_4 row0_7_5 row0_7_6 row0_7_7 row0_7_8 row0_7_9 row0_7_10 row0_7_11)
    (on_bands (BatchOK kind0 band8) row0_8_0 row0_8_1 row0_8_2 row0_8_3 row0_8_4 row0_8_5 row0_8_6 row0_8_7 row0_8_8 row0_8_9 row0_8_10 row0_8_11)
    (on_bands (BatchOK kind0 band9) row0_9_0 row0_9_1 row0_9_2 row0_9_3 row0_9_4 row0_9_5 row0_9_6 row0_9_7 row0_9_8 row0_9_9 row0_9_10 row0_9_11)
    (on_bands (BatchOK kind0 band10) row0_10_0 row0_10_1 row0_10_2 row0_10_3 row0_10_4 row0_10_5 row0_10_6 row0_10_7 row0_10_8 row0_10_9 row0_10_10 row0_10_11)
    (on_bands (BatchOK kind0 band11) row0_11_0 row0_11_1 row0_11_2 row0_11_3 row0_11_4 row0_11_5 row0_11_6 row0_11_7 row0_11_8 row0_11_9 row0_11_10 row0_11_11)
end T26.Quad
