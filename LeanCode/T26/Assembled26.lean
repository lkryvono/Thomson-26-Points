module
public import T26.AllX3
public import T26.Tables26Data
@[expose] public section
open T26 T26.Assembly T26.Census T26.Search T26.CaseGeometry
namespace X3
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def Chain (P : ℕ → Prop) (xs : List ℕ) := ∀ n ∈ xs, P n
theorem cons {P : ℕ → Prop} {x : ℕ} {xs : List ℕ} (a : P x) (b : Chain P xs) :
    Chain P (x :: xs) := by
  intro n h
  rcases List.mem_cons.mp h with rfl|e
  · exact a
  exact b n e
theorem nil {P : ℕ → Prop} : Chain P [] := fun _ h => absurd h List.not_mem_nil
def noClass (z : ℕ) :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → index A=z → ∃ l : Lane A, l.p.b<0
def found (s : Plan) (z : ℕ) :=
  ∀ {Y : Config} (A : Faceted Y), Actual A → index A=z → Nonempty (S.Receipts A (decode z) s)
def freeClass (z : ℕ) := Nonempty (D.Free (decode z))
structure SetFloor : Prop where
  c7_4_0 : noClass 135
  c8_4_0 : noClass 136
  c7_5_0 : noClass 167
  c8_5_0 : noClass 168
  c5_6_0 : noClass 197
  c6_6_0 : noClass 198
  c7_6_0 : noClass 199
  c8_6_0 : noClass 200
  c9_6_0 : noClass 201
  c0_7_0 : noClass 224
  c1_7_0 : noClass 225
  c2_7_0 : noClass 226
  c3_7_0 : noClass 227
  c4_7_0 : noClass 228
  c5_7_0 : noClass 229
  c6_7_0 : noClass 230
  c7_7_0 : noClass 231
  c8_7_0 : noClass 232
  c9_7_0 : noClass 233
  c2_8_0 : noClass 258
  c3_8_0 : noClass 259
  c4_8_0 : noClass 260
  c5_8_0 : noClass 261
  c6_8_0 : noClass 262
  c7_8_0 : noClass 263
  c8_8_0 : noClass 264
  c9_8_0 : noClass 265
  c10_8_0 : noClass 266
  c4_9_0 : noClass 292
  c5_9_0 : noClass 293
  c6_9_0 : noClass 294
  c7_9_0 : noClass 295
  c8_9_0 : noClass 296
  c9_9_0 : noClass 297
  c10_9_0 : noClass 298
  c6_10_0 : noClass 326
  c7_10_0 : noClass 327
  c8_10_0 : noClass 328
  c9_10_0 : noClass 329
  c10_10_0 : noClass 330
  c11_10_0 : noClass 331
  c8_11_0 : noClass 360
  c9_11_0 : noClass 361
  c10_11_0 : noClass 362
  c11_11_0 : noClass 363
  c10_12_0 : noClass 394
  c11_12_0 : noClass 395
  c12_12_0 : noClass 396
  c12_13_0 : noClass 428
  c7_0_1 : noClass 1031
  c7_1_1 : noClass 1063
  c6_2_1 : noClass 1094
  c7_2_1 : noClass 1095
  c8_2_1 : noClass 1096
  c3_3_1 : noClass 1123
  c4_3_1 : noClass 1124
  c5_3_1 : noClass 1125
  c6_3_1 : noClass 1126
  c7_3_1 : noClass 1127
  c8_3_1 : noClass 1128
  c0_4_1 : noClass 1152
  c1_4_1 : noClass 1153
  c2_4_1 : noClass 1154
  c3_4_1 : noClass 1155
  c4_4_1 : noClass 1156
  c5_4_1 : noClass 1157
  c6_4_1 : noClass 1158
  c7_4_1 : noClass 1159
  c8_4_1 : noClass 1160
  c9_4_1 : noClass 1161
  c0_5_1 : noClass 1184
  c1_5_1 : noClass 1185
  c2_5_1 : noClass 1186
  c3_5_1 : noClass 1187
  c4_5_1 : noClass 1188
  c5_5_1 : noClass 1189
  c6_5_1 : noClass 1190
  c7_5_1 : noClass 1191
  c8_5_1 : noClass 1192
  c9_5_1 : noClass 1193
  c1_6_1 : noClass 1217
  c2_6_1 : noClass 1218
  c3_6_1 : noClass 1219
  c4_6_1 : noClass 1220
  c5_6_1 : noClass 1221
  c6_6_1 : noClass 1222
  c7_6_1 : noClass 1223
  c8_6_1 : noClass 1224
  c9_6_1 : noClass 1225
  c10_6_1 : noClass 1226
  c3_7_1 : noClass 1251
  c4_7_1 : noClass 1252
  c5_7_1 : noClass 1253
  c6_7_1 : noClass 1254
  c7_7_1 : noClass 1255
  c8_7_1 : noClass 1256
  c9_7_1 : noClass 1257
  c10_7_1 : noClass 1258
  c5_8_1 : noClass 1285
  c6_8_1 : noClass 1286
  c7_8_1 : noClass 1287
  c8_8_1 : noClass 1288
  c9_8_1 : noClass 1289
  c10_8_1 : noClass 1290
  c11_8_1 : noClass 1291
  c7_9_1 : noClass 1319
  c8_9_1 : noClass 1320
  c9_9_1 : noClass 1321
  c10_9_1 : noClass 1322
  c11_9_1 : noClass 1323
  c9_10_1 : noClass 1353
  c10_10_1 : noClass 1354
  c11_10_1 : noClass 1355
  c12_10_1 : noClass 1356
  c11_11_1 : noClass 1387
  c12_11_1 : noClass 1388
  c13_12_1 : noClass 1421
theorem setFloor (a : SetFloor) : Chain (noClass) Buckets.Floor :=
  cons a.c7_4_0 (cons a.c8_4_0 (cons a.c7_5_0 (cons a.c8_5_0 (cons a.c5_6_0 (cons a.c6_6_0 (cons a.c7_6_0 (cons a.c8_6_0 (cons a.c9_6_0 (cons a.c0_7_0 (cons a.c1_7_0 (cons a.c2_7_0 (cons a.c3_7_0 (cons a.c4_7_0 (cons a.c5_7_0 (cons a.c6_7_0 (cons a.c7_7_0 (cons a.c8_7_0 (cons a.c9_7_0 (cons a.c2_8_0 (cons a.c3_8_0 (cons a.c4_8_0 (cons a.c5_8_0 (cons a.c6_8_0 (cons a.c7_8_0 (cons a.c8_8_0 (cons a.c9_8_0 (cons a.c10_8_0 (cons a.c4_9_0 (cons a.c5_9_0 (cons a.c6_9_0 (cons a.c7_9_0 (cons a.c8_9_0 (cons a.c9_9_0 (cons a.c10_9_0 (cons a.c6_10_0 (cons a.c7_10_0 (cons a.c8_10_0 (cons a.c9_10_0 (cons a.c10_10_0 (cons a.c11_10_0 (cons a.c8_11_0 (cons a.c9_11_0 (cons a.c10_11_0 (cons a.c11_11_0 (cons a.c10_12_0 (cons a.c11_12_0 (cons a.c12_12_0 (cons a.c12_13_0 (cons a.c7_0_1 (cons a.c7_1_1 (cons a.c6_2_1 (cons a.c7_2_1 (cons a.c8_2_1 (cons a.c3_3_1 (cons a.c4_3_1 (cons a.c5_3_1 (cons a.c6_3_1 (cons a.c7_3_1 (cons a.c8_3_1 (cons a.c0_4_1 (cons a.c1_4_1 (cons a.c2_4_1 (cons a.c3_4_1 (cons a.c4_4_1 (cons a.c5_4_1 (cons a.c6_4_1 (cons a.c7_4_1 (cons a.c8_4_1 (cons a.c9_4_1 (cons a.c0_5_1 (cons a.c1_5_1 (cons a.c2_5_1 (cons a.c3_5_1 (cons a.c4_5_1 (cons a.c5_5_1 (cons a.c6_5_1 (cons a.c7_5_1 (cons a.c8_5_1 (cons a.c9_5_1 (cons a.c1_6_1 (cons a.c2_6_1 (cons a.c3_6_1 (cons a.c4_6_1 (cons a.c5_6_1 (cons a.c6_6_1 (cons a.c7_6_1 (cons a.c8_6_1 (cons a.c9_6_1 (cons a.c10_6_1 (cons a.c3_7_1 (cons a.c4_7_1 (cons a.c5_7_1 (cons a.c6_7_1 (cons a.c7_7_1 (cons a.c8_7_1 (cons a.c9_7_1 (cons a.c10_7_1 (cons a.c5_8_1 (cons a.c6_8_1 (cons a.c7_8_1 (cons a.c8_8_1 (cons a.c9_8_1 (cons a.c10_8_1 (cons a.c11_8_1 (cons a.c7_9_1 (cons a.c8_9_1 (cons a.c9_9_1 (cons a.c10_9_1 (cons a.c11_9_1 (cons a.c9_10_1 (cons a.c10_10_1 (cons a.c11_10_1 (cons a.c12_10_1 (cons a.c11_11_1 (cons a.c12_11_1 (cons a.c13_12_1 (nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
structure SetFloorL (s : Plan) : Prop where
  c0_0_0 : found s 0
  c1_0_0 : found s 1
  c2_0_0 : found s 2
  c3_0_0 : found s 3
  c4_0_0 : found s 4
  c5_0_0 : found s 5
  c6_0_0 : found s 6
  c0_1_0 : found s 32
  c1_1_0 : found s 33
  c2_1_0 : found s 34
  c3_1_0 : found s 35
  c4_1_0 : found s 36
  c5_1_0 : found s 37
  c6_1_0 : found s 38
  c0_2_0 : found s 64
  c1_2_0 : found s 65
  c2_2_0 : found s 66
  c3_2_0 : found s 67
  c4_2_0 : found s 68
  c5_2_0 : found s 69
  c6_2_0 : found s 70
  c7_2_0 : found s 71
  c0_3_0 : found s 96
  c1_3_0 : found s 97
  c2_3_0 : found s 98
  c3_3_0 : found s 99
  c4_3_0 : found s 100
  c5_3_0 : found s 101
  c6_3_0 : found s 102
  c7_3_0 : found s 103
  c0_4_0 : found s 128
  c1_4_0 : found s 129
  c2_4_0 : found s 130
  c3_4_0 : found s 131
  c4_4_0 : found s 132
  c5_4_0 : found s 133
  c6_4_0 : found s 134
  c0_5_0 : found s 160
  c1_5_0 : found s 161
  c2_5_0 : found s 162
  c3_5_0 : found s 163
  c4_5_0 : found s 164
  c5_5_0 : found s 165
  c6_5_0 : found s 166
  c0_6_0 : found s 192
  c1_6_0 : found s 193
  c2_6_0 : found s 194
  c3_6_0 : found s 195
  c4_6_0 : found s 196
  c0_0_1 : found s 1024
  c1_0_1 : found s 1025
  c2_0_1 : found s 1026
  c3_0_1 : found s 1027
  c4_0_1 : found s 1028
  c5_0_1 : found s 1029
  c6_0_1 : found s 1030
  c0_1_1 : found s 1056
  c1_1_1 : found s 1057
  c2_1_1 : found s 1058
  c3_1_1 : found s 1059
  c4_1_1 : found s 1060
  c5_1_1 : found s 1061
  c6_1_1 : found s 1062
  c0_2_1 : found s 1088
  c1_2_1 : found s 1089
  c2_2_1 : found s 1090
  c3_2_1 : found s 1091
  c4_2_1 : found s 1092
  c5_2_1 : found s 1093
  c0_3_1 : found s 1120
  c1_3_1 : found s 1121
  c2_3_1 : found s 1122
theorem setFloorL (s : Plan) (a : SetFloorL s) : Chain (found s) Buckets.FloorL :=
  cons a.c0_0_0 (cons a.c1_0_0 (cons a.c2_0_0 (cons a.c3_0_0 (cons a.c4_0_0 (cons a.c5_0_0 (cons a.c6_0_0 (cons a.c0_1_0 (cons a.c1_1_0 (cons a.c2_1_0 (cons a.c3_1_0 (cons a.c4_1_0 (cons a.c5_1_0 (cons a.c6_1_0 (cons a.c0_2_0 (cons a.c1_2_0 (cons a.c2_2_0 (cons a.c3_2_0 (cons a.c4_2_0 (cons a.c5_2_0 (cons a.c6_2_0 (cons a.c7_2_0 (cons a.c0_3_0 (cons a.c1_3_0 (cons a.c2_3_0 (cons a.c3_3_0 (cons a.c4_3_0 (cons a.c5_3_0 (cons a.c6_3_0 (cons a.c7_3_0 (cons a.c0_4_0 (cons a.c1_4_0 (cons a.c2_4_0 (cons a.c3_4_0 (cons a.c4_4_0 (cons a.c5_4_0 (cons a.c6_4_0 (cons a.c0_5_0 (cons a.c1_5_0 (cons a.c2_5_0 (cons a.c3_5_0 (cons a.c4_5_0 (cons a.c5_5_0 (cons a.c6_5_0 (cons a.c0_6_0 (cons a.c1_6_0 (cons a.c2_6_0 (cons a.c3_6_0 (cons a.c4_6_0 (cons a.c0_0_1 (cons a.c1_0_1 (cons a.c2_0_1 (cons a.c3_0_1 (cons a.c4_0_1 (cons a.c5_0_1 (cons a.c6_0_1 (cons a.c0_1_1 (cons a.c1_1_1 (cons a.c2_1_1 (cons a.c3_1_1 (cons a.c4_1_1 (cons a.c5_1_1 (cons a.c6_1_1 (cons a.c0_2_1 (cons a.c1_2_1 (cons a.c2_2_1 (cons a.c3_2_1 (cons a.c4_2_1 (cons a.c5_2_1 (cons a.c0_3_1 (cons a.c1_3_1 (cons a.c2_3_1 (nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
structure SetFold : Prop where
  c7_0_2 : freeClass 2055
  c8_0_2 : freeClass 2056
  c0_1_2 : freeClass 2080
  c1_1_2 : freeClass 2081
  c2_1_2 : freeClass 2082
  c3_1_2 : freeClass 2083
  c4_1_2 : freeClass 2084
  c5_1_2 : freeClass 2085
  c6_1_2 : freeClass 2086
  c7_1_2 : freeClass 2087
  c8_1_2 : freeClass 2088
  c0_2_2 : freeClass 2112
  c1_2_2 : freeClass 2113
  c2_2_2 : freeClass 2114
  c3_2_2 : freeClass 2115
  c4_2_2 : freeClass 2116
  c5_2_2 : freeClass 2117
  c6_2_2 : freeClass 2118
  c7_2_2 : freeClass 2119
  c8_2_2 : freeClass 2120
  c9_2_2 : freeClass 2121
theorem setFold (a : SetFold) : Chain (freeClass) Buckets.Fold :=
  cons a.c7_0_2 (cons a.c8_0_2 (cons a.c0_1_2 (cons a.c1_1_2 (cons a.c2_1_2 (cons a.c3_1_2 (cons a.c4_1_2 (cons a.c5_1_2 (cons a.c6_1_2 (cons a.c7_1_2 (cons a.c8_1_2 (cons a.c0_2_2 (cons a.c1_2_2 (cons a.c2_2_2 (cons a.c3_2_2 (cons a.c4_2_2 (cons a.c5_2_2 (cons a.c6_2_2 (cons a.c7_2_2 (cons a.c8_2_2 (cons a.c9_2_2 (nil)))))))))))))))))))))
structure SetFoldL : Prop where
  c0_0_2 : freeClass 2048
  c1_0_2 : freeClass 2049
  c2_0_2 : freeClass 2050
  c3_0_2 : freeClass 2051
  c4_0_2 : freeClass 2052
  c5_0_2 : freeClass 2053
  c6_0_2 : freeClass 2054
theorem setFoldL (a : SetFoldL) : Chain (freeClass) Buckets.FoldL :=
  cons a.c0_0_2 (cons a.c1_0_2 (cons a.c2_0_2 (cons a.c3_0_2 (cons a.c4_0_2 (cons a.c5_0_2 (cons a.c6_0_2 (nil)))))))
theorem assembled {s : Plan} (p : Pages) (x : SetFloor) (y : SetFloorL s) (z : SetFold)
    (w : SetFoldL) : Certificates s where
  grid := p.grid
  free i h := h.elim (setFold z i) (setFoldL w i)
  excluded A a h := setFloor x _ h A a rfl
  paid A a h := setFloorL s y _ h A a rfl
end
end X3
