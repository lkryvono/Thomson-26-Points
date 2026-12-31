module
public import T26.Certificates.Maps26.Class.C0_0_0
public import T26.Certificates.Maps26.Class.C0_0_1
public import T26.Certificates.Maps26.Class.C0_0_2
public import T26.Certificates.Maps26.Class.C0_1_0
public import T26.Certificates.Maps26.Class.C0_1_1
public import T26.Certificates.Maps26.Class.C0_2_0
public import T26.Certificates.Maps26.Class.C0_2_1
public import T26.Certificates.Maps26.Class.C0_3_0
public import T26.Certificates.Maps26.Class.C0_3_1
public import T26.Certificates.Maps26.Class.C0_4_0
public import T26.Certificates.Maps26.Class.C0_5_0
public import T26.Certificates.Maps26.Class.C0_6_0
public import T26.Certificates.Maps26.Class.C1_0_0
public import T26.Certificates.Maps26.Class.C1_0_1
public import T26.Certificates.Maps26.Class.C1_0_2
public import T26.Certificates.Maps26.Class.C1_1_0
public import T26.Certificates.Maps26.Class.C1_1_1
public import T26.Certificates.Maps26.Class.C1_2_0
public import T26.Certificates.Maps26.Class.C1_2_1
public import T26.Certificates.Maps26.Class.C1_3_0
public import T26.Certificates.Maps26.Class.C1_3_1
public import T26.Certificates.Maps26.Class.C1_4_0
public import T26.Certificates.Maps26.Class.C1_5_0
public import T26.Certificates.Maps26.Class.C1_6_0
public import T26.Certificates.Maps26.Class.C2_0_0
public import T26.Certificates.Maps26.Class.C2_0_1
public import T26.Certificates.Maps26.Class.C2_0_2
public import T26.Certificates.Maps26.Class.C2_1_0
public import T26.Certificates.Maps26.Class.C2_1_1
public import T26.Certificates.Maps26.Class.C2_2_0
public import T26.Certificates.Maps26.Class.C2_2_1
public import T26.Certificates.Maps26.Class.C2_3_0
public import T26.Certificates.Maps26.Class.C2_3_1
public import T26.Certificates.Maps26.Class.C2_4_0
public import T26.Certificates.Maps26.Class.C2_5_0
public import T26.Certificates.Maps26.Class.C2_6_0
public import T26.Certificates.Maps26.Class.C3_0_0
public import T26.Certificates.Maps26.Class.C3_0_1
public import T26.Certificates.Maps26.Class.C3_0_2
public import T26.Certificates.Maps26.Class.C3_1_0
public import T26.Certificates.Maps26.Class.C3_1_1
public import T26.Certificates.Maps26.Class.C3_2_0
public import T26.Certificates.Maps26.Class.C3_2_1
public import T26.Certificates.Maps26.Class.C3_3_0
public import T26.Certificates.Maps26.Class.C3_4_0
public import T26.Certificates.Maps26.Class.C3_5_0
public import T26.Certificates.Maps26.Class.C3_6_0
public import T26.Certificates.Maps26.Class.C4_0_0
public import T26.Certificates.Maps26.Class.C4_0_1
public import T26.Certificates.Maps26.Class.C4_0_2
public import T26.Certificates.Maps26.Class.C4_1_0
public import T26.Certificates.Maps26.Class.C4_1_1
public import T26.Certificates.Maps26.Class.C4_2_0
public import T26.Certificates.Maps26.Class.C4_2_1
public import T26.Certificates.Maps26.Class.C4_3_0
public import T26.Certificates.Maps26.Class.C4_4_0
public import T26.Certificates.Maps26.Class.C4_5_0
public import T26.Certificates.Maps26.Class.C4_6_0
public import T26.Certificates.Maps26.Class.C5_0_0
public import T26.Certificates.Maps26.Class.C5_0_1
public import T26.Certificates.Maps26.Class.C5_0_2
public import T26.Certificates.Maps26.Class.C5_1_0
public import T26.Certificates.Maps26.Class.C5_1_1
public import T26.Certificates.Maps26.Class.C5_2_0
public import T26.Certificates.Maps26.Class.C5_2_1
public import T26.Certificates.Maps26.Class.C5_3_0
public import T26.Certificates.Maps26.Class.C5_4_0
public import T26.Certificates.Maps26.Class.C5_5_0
public import T26.Certificates.Maps26.Class.C6_0_0
public import T26.Certificates.Maps26.Class.C6_0_1
public import T26.Certificates.Maps26.Class.C6_0_2
public import T26.Certificates.Maps26.Class.C6_1_0
public import T26.Certificates.Maps26.Class.C6_1_1
public import T26.Certificates.Maps26.Class.C6_2_0
public import T26.Certificates.Maps26.Class.C6_3_0
public import T26.Certificates.Maps26.Class.C6_4_0
public import T26.Certificates.Maps26.Class.C6_5_0
public import T26.Certificates.Maps26.Class.C7_2_0
public import T26.Certificates.Maps26.Class.C7_3_0
/-!
# All classes of the search

`classes`: the lists of triangulations that the search leaves, one for every class. `fates`: each of them has a certificate.
-/
@[expose] public section
set_option maxRecDepth 20000
namespace Maps26
def classes : List (List Nat) := [
  T26.Search.Packed.Pilot.Batch.C0_0_0.maps,
  T26.Search.Packed.Pilot.Batch.C0_0_1.maps,
  T26.Twin.Search.Packed.Pilot.Batch.C0_0_2.maps,
  T26.Search.Packed.Pilot.Batch.C0_1_0.maps,
  T26.Search.Packed.Pilot.Batch.C0_1_1.maps,
  T26.Search.Packed.Pilot.Batch.C0_2_0.maps,
  T26.Search.Packed.Pilot.Batch.C0_2_1.maps,
  T26.Search.Packed.Pilot.Batch.C0_3_0.maps,
  T26.Search.Packed.Pilot.Batch.C0_3_1.maps,
  T26.Search.Packed.Pilot.Batch.C0_4_0.maps,
  T26.Search.Packed.Pilot.Batch.C0_5_0.maps,
  T26.Search.Packed.Pilot.Batch.C0_6_0.maps,
  T26.Search.Packed.Pilot.Batch.C1_0_0.maps,
  T26.Search.Packed.Pilot.Batch.C1_0_1.maps,
  T26.Twin.Search.Packed.Pilot.Batch.C1_0_2.maps,
  T26.Search.Packed.Pilot.Batch.C1_1_0.maps,
  T26.Search.Packed.Pilot.Batch.C1_1_1.maps,
  T26.Search.Packed.Pilot.Batch.C1_2_0.maps,
  T26.Search.Packed.Pilot.Batch.C1_2_1.maps,
  T26.Search.Packed.Pilot.Batch.C1_3_0.maps,
  T26.Search.Packed.Pilot.Batch.C1_3_1.maps,
  T26.Search.Packed.Pilot.Batch.C1_4_0.maps,
  T26.Search.Packed.Pilot.Batch.C1_5_0.maps,
  T26.Search.Packed.Pilot.Batch.C1_6_0.maps,
  T26.Search.Packed.Pilot.Batch.C2_0_0.maps,
  T26.Search.Packed.Pilot.Batch.C2_0_1.maps,
  T26.Twin.Search.Packed.Pilot.Batch.C2_0_2.maps,
  T26.Search.Packed.Pilot.Batch.C2_1_0.maps,
  T26.Search.Packed.Pilot.Batch.C2_1_1.maps,
  T26.Search.Packed.Pilot.Batch.C2_2_0.maps,
  T26.Search.Packed.Pilot.Batch.C2_2_1.maps,
  T26.Search.Packed.Pilot.Batch.C2_3_0.maps,
  T26.Search.Packed.Pilot.Batch.C2_3_1.maps,
  T26.Search.Packed.Pilot.Batch.C2_4_0.maps,
  T26.Search.Packed.Pilot.Batch.C2_5_0.maps,
  T26.Search.Packed.Pilot.Batch.C2_6_0.maps,
  T26.Search.Packed.Pilot.Batch.C3_0_0.maps,
  T26.Search.Packed.Pilot.Batch.C3_0_1.maps,
  T26.Twin.Search.Packed.Pilot.Batch.C3_0_2.maps,
  T26.Search.Packed.Pilot.Batch.C3_1_0.maps,
  T26.Search.Packed.Pilot.Batch.C3_1_1.maps,
  T26.Search.Packed.Pilot.Batch.C3_2_0.maps,
  T26.Search.Packed.Pilot.Batch.C3_2_1.maps,
  T26.Search.Packed.Pilot.Batch.C3_3_0.maps,
  T26.Search.Packed.Pilot.Batch.C3_4_0.maps,
  T26.Search.Packed.Pilot.Batch.C3_5_0.maps,
  T26.Search.Packed.Pilot.Batch.C3_6_0.maps,
  T26.Search.Packed.Pilot.Batch.C4_0_0.maps,
  T26.Search.Packed.Pilot.Batch.C4_0_1.maps,
  T26.Twin.Search.Packed.Pilot.Batch.C4_0_2.maps,
  T26.Search.Packed.Pilot.Batch.C4_1_0.maps,
  T26.Search.Packed.Pilot.Batch.C4_1_1.maps,
  T26.Search.Packed.Pilot.Batch.C4_2_0.maps,
  T26.Search.Packed.Pilot.Batch.C4_2_1.maps,
  T26.Search.Packed.Pilot.Batch.C4_3_0.maps,
  T26.Search.Packed.Pilot.Batch.C4_4_0.maps,
  T26.Search.Packed.Pilot.Batch.C4_5_0.maps,
  T26.Search.Packed.Pilot.Batch.C4_6_0.maps,
  T26.Search.Packed.Pilot.Batch.C5_0_0.maps,
  T26.Search.Packed.Pilot.Batch.C5_0_1.maps,
  T26.Twin.Search.Packed.Pilot.Batch.C5_0_2.maps,
  T26.Search.Packed.Pilot.Batch.C5_1_0.maps,
  T26.Search.Packed.Pilot.Batch.C5_1_1.maps,
  T26.Search.Packed.Pilot.Batch.C5_2_0.maps,
  T26.Search.Packed.Pilot.Batch.C5_2_1.maps,
  T26.Search.Packed.Pilot.Batch.C5_3_0.maps,
  T26.Search.Packed.Pilot.Batch.C5_4_0.maps,
  T26.Search.Packed.Pilot.Batch.C5_5_0.maps,
  T26.Search.Packed.Pilot.Batch.C6_0_0.maps,
  T26.Search.Packed.Pilot.Batch.C6_0_1.maps,
  T26.Twin.Search.Packed.Pilot.Batch.C6_0_2.maps,
  T26.Search.Packed.Pilot.Batch.C6_1_0.maps,
  T26.Search.Packed.Pilot.Batch.C6_1_1.maps,
  T26.Search.Packed.Pilot.Batch.C6_2_0.maps,
  T26.Search.Packed.Pilot.Batch.C6_3_0.maps,
  T26.Search.Packed.Pilot.Batch.C6_4_0.maps,
  T26.Search.Packed.Pilot.Batch.C6_5_0.maps,
  T26.Search.Packed.Pilot.Batch.C7_2_0.maps,
  T26.Search.Packed.Pilot.Batch.C7_3_0.maps]
theorem none : ∀ l ∈ ([] : List (List Nat)), ∀ s ∈ l, Fate s := fun _ h => absurd h List.not_mem_nil
theorem more {l : List Nat} {ls : List (List Nat)} (h : ∀ s ∈ l, Fate s) (t : ∀ l ∈ ls, ∀ s ∈ l, Fate s) :
    ∀ m ∈ l :: ls, ∀ s ∈ m, Fate s := by
  intro m e
  rcases List.mem_cons.mp e with rfl|e
  · exact h
  · exact t m e
theorem fates : ∀ l ∈ classes, ∀ s ∈ l, Fate s :=
  more C0_0_0.fate <|
  more C0_0_1.fate <|
  more C0_0_2.fate <|
  more C0_1_0.fate <|
  more C0_1_1.fate <|
  more C0_2_0.fate <|
  more C0_2_1.fate <|
  more C0_3_0.fate <|
  more C0_3_1.fate <|
  more C0_4_0.fate <|
  more C0_5_0.fate <|
  more C0_6_0.fate <|
  more C1_0_0.fate <|
  more C1_0_1.fate <|
  more C1_0_2.fate <|
  more C1_1_0.fate <|
  more C1_1_1.fate <|
  more C1_2_0.fate <|
  more C1_2_1.fate <|
  more C1_3_0.fate <|
  more C1_3_1.fate <|
  more C1_4_0.fate <|
  more C1_5_0.fate <|
  more C1_6_0.fate <|
  more C2_0_0.fate <|
  more C2_0_1.fate <|
  more C2_0_2.fate <|
  more C2_1_0.fate <|
  more C2_1_1.fate <|
  more C2_2_0.fate <|
  more C2_2_1.fate <|
  more C2_3_0.fate <|
  more C2_3_1.fate <|
  more C2_4_0.fate <|
  more C2_5_0.fate <|
  more C2_6_0.fate <|
  more C3_0_0.fate <|
  more C3_0_1.fate <|
  more C3_0_2.fate <|
  more C3_1_0.fate <|
  more C3_1_1.fate <|
  more C3_2_0.fate <|
  more C3_2_1.fate <|
  more C3_3_0.fate <|
  more C3_4_0.fate <|
  more C3_5_0.fate <|
  more C3_6_0.fate <|
  more C4_0_0.fate <|
  more C4_0_1.fate <|
  more C4_0_2.fate <|
  more C4_1_0.fate <|
  more C4_1_1.fate <|
  more C4_2_0.fate <|
  more C4_2_1.fate <|
  more C4_3_0.fate <|
  more C4_4_0.fate <|
  more C4_5_0.fate <|
  more C4_6_0.fate <|
  more C5_0_0.fate <|
  more C5_0_1.fate <|
  more C5_0_2.fate <|
  more C5_1_0.fate <|
  more C5_1_1.fate <|
  more C5_2_0.fate <|
  more C5_2_1.fate <|
  more C5_3_0.fate <|
  more C5_4_0.fate <|
  more C5_5_0.fate <|
  more C6_0_0.fate <|
  more C6_0_1.fate <|
  more C6_0_2.fate <|
  more C6_1_0.fate <|
  more C6_1_1.fate <|
  more C6_2_0.fate <|
  more C6_3_0.fate <|
  more C6_4_0.fate <|
  more C6_5_0.fate <|
  more C7_2_0.fate <|
  more C7_3_0.fate <| none
theorem C0_0_0.mem : T26.Search.Packed.Pilot.Batch.C0_0_0.maps ∈ classes := List.mem_of_getElem? (i := 0) rfl
theorem C0_0_1.mem : T26.Search.Packed.Pilot.Batch.C0_0_1.maps ∈ classes := List.mem_of_getElem? (i := 1) rfl
theorem C0_0_2.mem : T26.Twin.Search.Packed.Pilot.Batch.C0_0_2.maps ∈ classes := List.mem_of_getElem? (i := 2) rfl
theorem C0_1_0.mem : T26.Search.Packed.Pilot.Batch.C0_1_0.maps ∈ classes := List.mem_of_getElem? (i := 3) rfl
theorem C0_1_1.mem : T26.Search.Packed.Pilot.Batch.C0_1_1.maps ∈ classes := List.mem_of_getElem? (i := 4) rfl
theorem C0_2_0.mem : T26.Search.Packed.Pilot.Batch.C0_2_0.maps ∈ classes := List.mem_of_getElem? (i := 5) rfl
theorem C0_2_1.mem : T26.Search.Packed.Pilot.Batch.C0_2_1.maps ∈ classes := List.mem_of_getElem? (i := 6) rfl
theorem C0_3_0.mem : T26.Search.Packed.Pilot.Batch.C0_3_0.maps ∈ classes := List.mem_of_getElem? (i := 7) rfl
theorem C0_3_1.mem : T26.Search.Packed.Pilot.Batch.C0_3_1.maps ∈ classes := List.mem_of_getElem? (i := 8) rfl
theorem C0_4_0.mem : T26.Search.Packed.Pilot.Batch.C0_4_0.maps ∈ classes := List.mem_of_getElem? (i := 9) rfl
theorem C0_5_0.mem : T26.Search.Packed.Pilot.Batch.C0_5_0.maps ∈ classes := List.mem_of_getElem? (i := 10) rfl
theorem C0_6_0.mem : T26.Search.Packed.Pilot.Batch.C0_6_0.maps ∈ classes := List.mem_of_getElem? (i := 11) rfl
theorem C1_0_0.mem : T26.Search.Packed.Pilot.Batch.C1_0_0.maps ∈ classes := List.mem_of_getElem? (i := 12) rfl
theorem C1_0_1.mem : T26.Search.Packed.Pilot.Batch.C1_0_1.maps ∈ classes := List.mem_of_getElem? (i := 13) rfl
theorem C1_0_2.mem : T26.Twin.Search.Packed.Pilot.Batch.C1_0_2.maps ∈ classes := List.mem_of_getElem? (i := 14) rfl
theorem C1_1_0.mem : T26.Search.Packed.Pilot.Batch.C1_1_0.maps ∈ classes := List.mem_of_getElem? (i := 15) rfl
theorem C1_1_1.mem : T26.Search.Packed.Pilot.Batch.C1_1_1.maps ∈ classes := List.mem_of_getElem? (i := 16) rfl
theorem C1_2_0.mem : T26.Search.Packed.Pilot.Batch.C1_2_0.maps ∈ classes := List.mem_of_getElem? (i := 17) rfl
theorem C1_2_1.mem : T26.Search.Packed.Pilot.Batch.C1_2_1.maps ∈ classes := List.mem_of_getElem? (i := 18) rfl
theorem C1_3_0.mem : T26.Search.Packed.Pilot.Batch.C1_3_0.maps ∈ classes := List.mem_of_getElem? (i := 19) rfl
theorem C1_3_1.mem : T26.Search.Packed.Pilot.Batch.C1_3_1.maps ∈ classes := List.mem_of_getElem? (i := 20) rfl
theorem C1_4_0.mem : T26.Search.Packed.Pilot.Batch.C1_4_0.maps ∈ classes := List.mem_of_getElem? (i := 21) rfl
theorem C1_5_0.mem : T26.Search.Packed.Pilot.Batch.C1_5_0.maps ∈ classes := List.mem_of_getElem? (i := 22) rfl
theorem C1_6_0.mem : T26.Search.Packed.Pilot.Batch.C1_6_0.maps ∈ classes := List.mem_of_getElem? (i := 23) rfl
theorem C2_0_0.mem : T26.Search.Packed.Pilot.Batch.C2_0_0.maps ∈ classes := List.mem_of_getElem? (i := 24) rfl
theorem C2_0_1.mem : T26.Search.Packed.Pilot.Batch.C2_0_1.maps ∈ classes := List.mem_of_getElem? (i := 25) rfl
theorem C2_0_2.mem : T26.Twin.Search.Packed.Pilot.Batch.C2_0_2.maps ∈ classes := List.mem_of_getElem? (i := 26) rfl
theorem C2_1_0.mem : T26.Search.Packed.Pilot.Batch.C2_1_0.maps ∈ classes := List.mem_of_getElem? (i := 27) rfl
theorem C2_1_1.mem : T26.Search.Packed.Pilot.Batch.C2_1_1.maps ∈ classes := List.mem_of_getElem? (i := 28) rfl
theorem C2_2_0.mem : T26.Search.Packed.Pilot.Batch.C2_2_0.maps ∈ classes := List.mem_of_getElem? (i := 29) rfl
theorem C2_2_1.mem : T26.Search.Packed.Pilot.Batch.C2_2_1.maps ∈ classes := List.mem_of_getElem? (i := 30) rfl
theorem C2_3_0.mem : T26.Search.Packed.Pilot.Batch.C2_3_0.maps ∈ classes := List.mem_of_getElem? (i := 31) rfl
theorem C2_3_1.mem : T26.Search.Packed.Pilot.Batch.C2_3_1.maps ∈ classes := List.mem_of_getElem? (i := 32) rfl
theorem C2_4_0.mem : T26.Search.Packed.Pilot.Batch.C2_4_0.maps ∈ classes := List.mem_of_getElem? (i := 33) rfl
theorem C2_5_0.mem : T26.Search.Packed.Pilot.Batch.C2_5_0.maps ∈ classes := List.mem_of_getElem? (i := 34) rfl
theorem C2_6_0.mem : T26.Search.Packed.Pilot.Batch.C2_6_0.maps ∈ classes := List.mem_of_getElem? (i := 35) rfl
theorem C3_0_0.mem : T26.Search.Packed.Pilot.Batch.C3_0_0.maps ∈ classes := List.mem_of_getElem? (i := 36) rfl
theorem C3_0_1.mem : T26.Search.Packed.Pilot.Batch.C3_0_1.maps ∈ classes := List.mem_of_getElem? (i := 37) rfl
theorem C3_0_2.mem : T26.Twin.Search.Packed.Pilot.Batch.C3_0_2.maps ∈ classes := List.mem_of_getElem? (i := 38) rfl
theorem C3_1_0.mem : T26.Search.Packed.Pilot.Batch.C3_1_0.maps ∈ classes := List.mem_of_getElem? (i := 39) rfl
theorem C3_1_1.mem : T26.Search.Packed.Pilot.Batch.C3_1_1.maps ∈ classes := List.mem_of_getElem? (i := 40) rfl
theorem C3_2_0.mem : T26.Search.Packed.Pilot.Batch.C3_2_0.maps ∈ classes := List.mem_of_getElem? (i := 41) rfl
theorem C3_2_1.mem : T26.Search.Packed.Pilot.Batch.C3_2_1.maps ∈ classes := List.mem_of_getElem? (i := 42) rfl
theorem C3_3_0.mem : T26.Search.Packed.Pilot.Batch.C3_3_0.maps ∈ classes := List.mem_of_getElem? (i := 43) rfl
theorem C3_4_0.mem : T26.Search.Packed.Pilot.Batch.C3_4_0.maps ∈ classes := List.mem_of_getElem? (i := 44) rfl
theorem C3_5_0.mem : T26.Search.Packed.Pilot.Batch.C3_5_0.maps ∈ classes := List.mem_of_getElem? (i := 45) rfl
theorem C3_6_0.mem : T26.Search.Packed.Pilot.Batch.C3_6_0.maps ∈ classes := List.mem_of_getElem? (i := 46) rfl
theorem C4_0_0.mem : T26.Search.Packed.Pilot.Batch.C4_0_0.maps ∈ classes := List.mem_of_getElem? (i := 47) rfl
theorem C4_0_1.mem : T26.Search.Packed.Pilot.Batch.C4_0_1.maps ∈ classes := List.mem_of_getElem? (i := 48) rfl
theorem C4_0_2.mem : T26.Twin.Search.Packed.Pilot.Batch.C4_0_2.maps ∈ classes := List.mem_of_getElem? (i := 49) rfl
theorem C4_1_0.mem : T26.Search.Packed.Pilot.Batch.C4_1_0.maps ∈ classes := List.mem_of_getElem? (i := 50) rfl
theorem C4_1_1.mem : T26.Search.Packed.Pilot.Batch.C4_1_1.maps ∈ classes := List.mem_of_getElem? (i := 51) rfl
theorem C4_2_0.mem : T26.Search.Packed.Pilot.Batch.C4_2_0.maps ∈ classes := List.mem_of_getElem? (i := 52) rfl
theorem C4_2_1.mem : T26.Search.Packed.Pilot.Batch.C4_2_1.maps ∈ classes := List.mem_of_getElem? (i := 53) rfl
theorem C4_3_0.mem : T26.Search.Packed.Pilot.Batch.C4_3_0.maps ∈ classes := List.mem_of_getElem? (i := 54) rfl
theorem C4_4_0.mem : T26.Search.Packed.Pilot.Batch.C4_4_0.maps ∈ classes := List.mem_of_getElem? (i := 55) rfl
theorem C4_5_0.mem : T26.Search.Packed.Pilot.Batch.C4_5_0.maps ∈ classes := List.mem_of_getElem? (i := 56) rfl
theorem C4_6_0.mem : T26.Search.Packed.Pilot.Batch.C4_6_0.maps ∈ classes := List.mem_of_getElem? (i := 57) rfl
theorem C5_0_0.mem : T26.Search.Packed.Pilot.Batch.C5_0_0.maps ∈ classes := List.mem_of_getElem? (i := 58) rfl
theorem C5_0_1.mem : T26.Search.Packed.Pilot.Batch.C5_0_1.maps ∈ classes := List.mem_of_getElem? (i := 59) rfl
theorem C5_0_2.mem : T26.Twin.Search.Packed.Pilot.Batch.C5_0_2.maps ∈ classes := List.mem_of_getElem? (i := 60) rfl
theorem C5_1_0.mem : T26.Search.Packed.Pilot.Batch.C5_1_0.maps ∈ classes := List.mem_of_getElem? (i := 61) rfl
theorem C5_1_1.mem : T26.Search.Packed.Pilot.Batch.C5_1_1.maps ∈ classes := List.mem_of_getElem? (i := 62) rfl
theorem C5_2_0.mem : T26.Search.Packed.Pilot.Batch.C5_2_0.maps ∈ classes := List.mem_of_getElem? (i := 63) rfl
theorem C5_2_1.mem : T26.Search.Packed.Pilot.Batch.C5_2_1.maps ∈ classes := List.mem_of_getElem? (i := 64) rfl
theorem C5_3_0.mem : T26.Search.Packed.Pilot.Batch.C5_3_0.maps ∈ classes := List.mem_of_getElem? (i := 65) rfl
theorem C5_4_0.mem : T26.Search.Packed.Pilot.Batch.C5_4_0.maps ∈ classes := List.mem_of_getElem? (i := 66) rfl
theorem C5_5_0.mem : T26.Search.Packed.Pilot.Batch.C5_5_0.maps ∈ classes := List.mem_of_getElem? (i := 67) rfl
theorem C6_0_0.mem : T26.Search.Packed.Pilot.Batch.C6_0_0.maps ∈ classes := List.mem_of_getElem? (i := 68) rfl
theorem C6_0_1.mem : T26.Search.Packed.Pilot.Batch.C6_0_1.maps ∈ classes := List.mem_of_getElem? (i := 69) rfl
theorem C6_0_2.mem : T26.Twin.Search.Packed.Pilot.Batch.C6_0_2.maps ∈ classes := List.mem_of_getElem? (i := 70) rfl
theorem C6_1_0.mem : T26.Search.Packed.Pilot.Batch.C6_1_0.maps ∈ classes := List.mem_of_getElem? (i := 71) rfl
theorem C6_1_1.mem : T26.Search.Packed.Pilot.Batch.C6_1_1.maps ∈ classes := List.mem_of_getElem? (i := 72) rfl
theorem C6_2_0.mem : T26.Search.Packed.Pilot.Batch.C6_2_0.maps ∈ classes := List.mem_of_getElem? (i := 73) rfl
theorem C6_3_0.mem : T26.Search.Packed.Pilot.Batch.C6_3_0.maps ∈ classes := List.mem_of_getElem? (i := 74) rfl
theorem C6_4_0.mem : T26.Search.Packed.Pilot.Batch.C6_4_0.maps ∈ classes := List.mem_of_getElem? (i := 75) rfl
theorem C6_5_0.mem : T26.Search.Packed.Pilot.Batch.C6_5_0.maps ∈ classes := List.mem_of_getElem? (i := 76) rfl
theorem C7_2_0.mem : T26.Search.Packed.Pilot.Batch.C7_2_0.maps ∈ classes := List.mem_of_getElem? (i := 77) rfl
theorem C7_3_0.mem : T26.Search.Packed.Pilot.Batch.C7_3_0.maps ∈ classes := List.mem_of_getElem? (i := 78) rfl
end Maps26
