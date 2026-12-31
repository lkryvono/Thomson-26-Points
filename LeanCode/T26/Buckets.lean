module
public import T26.R6.ActualRun
public import T26.Scan26.SingleCore
public import T26.R6.LimitT
@[expose] public section
open Finset T26 T26.Assembly T26.CaseGeometry T26.Search T26.Search.Surface T26.Census
namespace Buckets
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 18000
def FloorL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 32, 33, 34, 35, 36, 37, 38, 64, 65, 66, 67, 68, 69, 70, 71, 96, 97, 98, 99, 100, 101, 102, 103, 128, 129, 130, 131, 132, 133, 134, 160, 161, 162, 163, 164, 165, 166, 192, 193, 194, 195, 196, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1088, 1089, 1090, 1091, 1092, 1093, 1120, 1121, 1122]
def Floor : List ℕ := [135, 136, 167, 168, 197, 198, 199, 200, 201, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 258, 259, 260, 261, 262, 263, 264, 265, 266, 292, 293, 294, 295, 296, 297, 298, 326, 327, 328, 329, 330, 331, 360, 361, 362, 363, 394, 395, 396, 428, 1031, 1063, 1094, 1095, 1096, 1123, 1124, 1125, 1126, 1127, 1128, 1152, 1153, 1154, 1155, 1156, 1157, 1158, 1159, 1160, 1161, 1184, 1185, 1186, 1187, 1188, 1189, 1190, 1191, 1192, 1193, 1217, 1218, 1219, 1220, 1221, 1222, 1223, 1224, 1225, 1226, 1251, 1252, 1253, 1254, 1255, 1256, 1257, 1258, 1285, 1286, 1287, 1288, 1289, 1290, 1291, 1319, 1320, 1321, 1322, 1323, 1353, 1354, 1355, 1356, 1387, 1388, 1421]
def FoldL : List ℕ := [2048, 2049, 2050, 2051, 2052, 2053, 2054]
def Fold : List ℕ := [2055, 2056, 2080, 2081, 2082, 2083, 2084, 2085, 2086, 2087, 2088, 2112, 2113, 2114, 2115, 2116, 2117, 2118, 2119, 2120, 2121]
def Plane : List ℕ := [2144, 2145, 2146, 2147, 2148, 2149, 2150, 2151, 2152, 2153, 2176, 2177, 2178, 2179, 2180, 2181, 2182, 2183, 2184, 2185, 2186, 2210, 2211, 2212, 2213, 2214, 2215, 2216, 2217, 2218, 2244, 2245, 2246, 2247, 2248, 2249, 2250, 2251, 2278, 2279, 2280, 2281, 2282, 2283, 2312, 2313, 2314, 2315, 2316, 2346, 2347, 2348, 2380, 2381]

theorem outside : ∀ i ∈ census, i ∈ live ∨ i ∈ Floor ∨ i ∈ Fold ∨ i ∈ Plane := by
  have a : census.all (fun i => live.contains i || Floor.contains i ||
      Fold.contains i || Plane.contains i) = true := by decide +kernel
  simpa only [List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem,or_assoc] using a
theorem inside : ∀ i ∈ live, i ∈ FloorL ∨ i ∈ FoldL := by
  have a : live.all (fun i => FloorL.contains i || FoldL.contains i) = true := by decide +kernel
  simpa only [List.all_eq_true,Bool.or_eq_true,List.contains_iff_mem] using a
theorem ranges : (∀ i ∈ Plane, 2 ≤ i/1024 ∧ 3 ≤ i/32%32) ∧ (∀ i ∈ FloorL, i/1024 ≤ 1) := by decide +kernel
end
end Buckets
