module
public import T26.Certificates.QuadK.QuadK3_0
public import T26.Certificates.QuadK.QuadK3_1
public import T26.Certificates.QuadK.QuadK3_2
public import T26.Certificates.QuadK.QuadK3_3
public import T26.Certificates.QuadK.QuadK3_4
public import T26.Certificates.QuadK.QuadK3_5
public import T26.Certificates.QuadK.QuadK3_6
public import T26.Certificates.QuadK.QuadK3_7
public import T26.Certificates.QuadK.QuadK3_8
public import T26.Certificates.QuadK.QuadK3_9
public import T26.Certificates.QuadK.QuadK3_10
public import T26.Certificates.QuadK.QuadK3_11

@[expose] public section

namespace T26.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem covered3 : Covered kind3 :=
  on_bands (fun a => ∀ b ∈ bands, BatchOK kind3 a b)
    (on_bands (BatchOK kind3 band0) row3_0_0 row3_0_1 row3_0_2 row3_0_3 row3_0_4 row3_0_5 row3_0_6 row3_0_7 row3_0_8 row3_0_9 row3_0_10 row3_0_11)
    (on_bands (BatchOK kind3 band1) row3_1_0 row3_1_1 row3_1_2 row3_1_3 row3_1_4 row3_1_5 row3_1_6 row3_1_7 row3_1_8 row3_1_9 row3_1_10 row3_1_11)
    (on_bands (BatchOK kind3 band2) row3_2_0 row3_2_1 row3_2_2 row3_2_3 row3_2_4 row3_2_5 row3_2_6 row3_2_7 row3_2_8 row3_2_9 row3_2_10 row3_2_11)
    (on_bands (BatchOK kind3 band3) row3_3_0 row3_3_1 row3_3_2 row3_3_3 row3_3_4 row3_3_5 row3_3_6 row3_3_7 row3_3_8 row3_3_9 row3_3_10 row3_3_11)
    (on_bands (BatchOK kind3 band4) row3_4_0 row3_4_1 row3_4_2 row3_4_3 row3_4_4 row3_4_5 row3_4_6 row3_4_7 row3_4_8 row3_4_9 row3_4_10 row3_4_11)
    (on_bands (BatchOK kind3 band5) row3_5_0 row3_5_1 row3_5_2 row3_5_3 row3_5_4 row3_5_5 row3_5_6 row3_5_7 row3_5_8 row3_5_9 row3_5_10 row3_5_11)
    (on_bands (BatchOK kind3 band6) row3_6_0 row3_6_1 row3_6_2 row3_6_3 row3_6_4 row3_6_5 row3_6_6 row3_6_7 row3_6_8 row3_6_9 row3_6_10 row3_6_11)
    (on_bands (BatchOK kind3 band7) row3_7_0 row3_7_1 row3_7_2 row3_7_3 row3_7_4 row3_7_5 row3_7_6 row3_7_7 row3_7_8 row3_7_9 row3_7_10 row3_7_11)
    (on_bands (BatchOK kind3 band8) row3_8_0 row3_8_1 row3_8_2 row3_8_3 row3_8_4 row3_8_5 row3_8_6 row3_8_7 row3_8_8 row3_8_9 row3_8_10 row3_8_11)
    (on_bands (BatchOK kind3 band9) row3_9_0 row3_9_1 row3_9_2 row3_9_3 row3_9_4 row3_9_5 row3_9_6 row3_9_7 row3_9_8 row3_9_9 row3_9_10 row3_9_11)
    (on_bands (BatchOK kind3 band10) row3_10_0 row3_10_1 row3_10_2 row3_10_3 row3_10_4 row3_10_5 row3_10_6 row3_10_7 row3_10_8 row3_10_9 row3_10_10 row3_10_11)
    (on_bands (BatchOK kind3 band11) row3_11_0 row3_11_1 row3_11_2 row3_11_3 row3_11_4 row3_11_5 row3_11_6 row3_11_7 row3_11_8 row3_11_9 row3_11_10 row3_11_11)
end T26.Quad
