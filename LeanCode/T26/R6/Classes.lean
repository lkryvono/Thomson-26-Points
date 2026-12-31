module
public import T26.Count15

/-!
# The classes of the search

`index A` is `n4 + 32 n7 + 1024 n8`, where `nk` is the number of vertices with `k` neighbours. The list
contains the classes for which the search is made. That no other class occurs is the statement `Counts`.
-/

@[expose] public section
namespace T26.Census
def live : List ℕ := [
  0, 1, 2, 3, 4, 5, 6, 32, 33, 34, 35, 36, 37, 38, 64, 65, 66, 67, 68, 69, 70, 71, 96, 97, 98, 99, 100,
  101, 102, 103, 128, 129, 130, 131, 132, 133, 134, 160, 161, 162, 163, 164, 165, 166, 192, 193, 194, 195,
  196, 1024, 1025, 1026, 1027, 1028, 1029, 1030, 1056, 1057, 1058, 1059, 1060, 1061, 1062, 1088, 1089,
  1090, 1091, 1092, 1093, 1120, 1121, 1122, 2048, 2049, 2050, 2051, 2052, 2053, 2054]
theorem live_count : live.length=79 := by decide +kernel
theorem live_known : ∀ x ∈ live, x ∈ census := by decide +kernel
end T26.Census
