module
public import T26.Certificates.QuadK.QuadK1_0
public import T26.Certificates.QuadK.QuadK1_1
public import T26.Certificates.QuadK.QuadK1_2
public import T26.Certificates.QuadK.QuadK1_3
public import T26.Certificates.QuadK.QuadK1_4
public import T26.Certificates.QuadK.QuadK1_5
public import T26.Certificates.QuadK.QuadK1_6
public import T26.Certificates.QuadK.QuadK1_7
public import T26.Certificates.QuadK.QuadK1_8
public import T26.Certificates.QuadK.QuadK1_9
public import T26.Certificates.QuadK.QuadK1_10
public import T26.Certificates.QuadK.QuadK1_11

@[expose] public section

namespace T26.Quad
set_option maxHeartbeats 0
set_option maxRecDepth 35000
theorem covered1 : Covered kind1 :=
  on_bands (fun a => ∀ b ∈ bands, BatchOK kind1 a b)
    (on_bands (BatchOK kind1 band0) row1_0_0 row1_0_1 row1_0_2 row1_0_3 row1_0_4 row1_0_5 row1_0_6 row1_0_7 row1_0_8 row1_0_9 row1_0_10 row1_0_11)
    (on_bands (BatchOK kind1 band1) row1_1_0 row1_1_1 row1_1_2 row1_1_3 row1_1_4 row1_1_5 row1_1_6 row1_1_7 row1_1_8 row1_1_9 row1_1_10 row1_1_11)
    (on_bands (BatchOK kind1 band2) row1_2_0 row1_2_1 row1_2_2 row1_2_3 row1_2_4 row1_2_5 row1_2_6 row1_2_7 row1_2_8 row1_2_9 row1_2_10 row1_2_11)
    (on_bands (BatchOK kind1 band3) row1_3_0 row1_3_1 row1_3_2 row1_3_3 row1_3_4 row1_3_5 row1_3_6 row1_3_7 row1_3_8 row1_3_9 row1_3_10 row1_3_11)
    (on_bands (BatchOK kind1 band4) row1_4_0 row1_4_1 row1_4_2 row1_4_3 row1_4_4 row1_4_5 row1_4_6 row1_4_7 row1_4_8 row1_4_9 row1_4_10 row1_4_11)
    (on_bands (BatchOK kind1 band5) row1_5_0 row1_5_1 row1_5_2 row1_5_3 row1_5_4 row1_5_5 row1_5_6 row1_5_7 row1_5_8 row1_5_9 row1_5_10 row1_5_11)
    (on_bands (BatchOK kind1 band6) row1_6_0 row1_6_1 row1_6_2 row1_6_3 row1_6_4 row1_6_5 row1_6_6 row1_6_7 row1_6_8 row1_6_9 row1_6_10 row1_6_11)
    (on_bands (BatchOK kind1 band7) row1_7_0 row1_7_1 row1_7_2 row1_7_3 row1_7_4 row1_7_5 row1_7_6 row1_7_7 row1_7_8 row1_7_9 row1_7_10 row1_7_11)
    (on_bands (BatchOK kind1 band8) row1_8_0 row1_8_1 row1_8_2 row1_8_3 row1_8_4 row1_8_5 row1_8_6 row1_8_7 row1_8_8 row1_8_9 row1_8_10 row1_8_11)
    (on_bands (BatchOK kind1 band9) row1_9_0 row1_9_1 row1_9_2 row1_9_3 row1_9_4 row1_9_5 row1_9_6 row1_9_7 row1_9_8 row1_9_9 row1_9_10 row1_9_11)
    (on_bands (BatchOK kind1 band10) row1_10_0 row1_10_1 row1_10_2 row1_10_3 row1_10_4 row1_10_5 row1_10_6 row1_10_7 row1_10_8 row1_10_9 row1_10_10 row1_10_11)
    (on_bands (BatchOK kind1 band11) row1_11_0 row1_11_1 row1_11_2 row1_11_3 row1_11_4 row1_11_5 row1_11_6 row1_11_7 row1_11_8 row1_11_9 row1_11_10 row1_11_11)
end T26.Quad
