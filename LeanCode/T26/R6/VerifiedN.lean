module
public import T26.R6.Checks
public import T26.R6.GateN4
public import T26.R6.GateN5
public import T26.R6.GateN6

@[expose] public section
namespace T26.Wide.N
open Rims
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
theorem totals : B.plane.Totals L := by unfold Plane.Totals; decide +kernel
theorem sector : B.plane.sectors := Book.no_sectors rfl
theorem credit4 : B.plane.Words L 0 4 := by
  refine Book.words (b:=123162572307754) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate4
  intro l hl
  rw [show B.labels 0 = [0, 1, 2] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit5 : B.plane.Words L 1 5 := by
  refine Book.words (b:=118752110490990) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate5
  intro l hl
  rw [show B.labels 1 = [3, 4, 5] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit6 : B.plane.Words L 2 6 := by
  refine Book.words (b:=114341648674226) (by decide) (by decide) (by decide) (by decide +kernel) ?_ gate6
  intro l hl
  rw [show B.labels 2 = [6, 7, 8] by rfl] at hl
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
  rcases hl with rfl|rfl|rfl <;> apply Book.theta <;> unfold Book.angles <;> decide +kernel
theorem credit7 : B.plane.High L 3 7 :=
  Book.high_ok (l:=9) (v:=2201877389252) rfl rfl (by decide +kernel)
    (by unfold Book.angles;decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem credit9 : B.plane.High L 4 9 :=
  Book.high_ok (l:=10) (v:=2204325618831) rfl rfl (by decide +kernel)
    (by unfold Book.angles;decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem certified : Nine B.plane L := ⟨by decide,totals,sector,credit4,credit5,credit6,credit7,credit9⟩
end T26.Wide.N
