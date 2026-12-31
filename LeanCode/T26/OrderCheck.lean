module
public import T26.Order
public import T26.Bounds
public import T26.OrbitValues
public import T26.R6.Pair26
public import T26.R6.P11
public import T26.R6.P12

/-! The main results on distances and degrees, stated with the constants of `Order`. -/

public section
namespace T26.Order
open CaseGeometry Finset Thomson26
open scoped RealInnerProductSpace
variable {Y : Config}

theorem points_eq : (univ : Finset Label).card = points := by simp [Label]

theorem energy_lt (hy : minimizes Y) : energy Y < ceiling := Orbit.minimum_ceiling hy

theorem separated (hy : minimizes Y) {i j : Label} (ij : i ≠ j) : separation < chord Y i j :=
  (bounds_of_ceiling hy (low_of_min hy)).sep i j ij

theorem supported (hy : minimizes Y) (n : V) (hn : ‖n‖ = 1) : ∃ i, support < ⟪n,Y i⟫ :=
  (bounds_of_ceiling hy (low_of_min hy)).cap n hn

theorem edge_short (hy : minimizes Y) {A : Faceted Y} (g : Ready26 A) {i j : Label} (e : A.Edge i j) :
    chord Y i j < longest := g.geo.short i j e

theorem edge_of_near (hy : minimizes Y) {A : Faceted Y} (g : Ready26 A) {i j : Label} (ij : i ≠ j)
    (h : chord Y i j ≤ exposed) : A.Edge i j := g.geo.contact i j ij h

theorem face_side (hy : minimizes Y) {A : Faceted Y} (g : Ready26 A) {i j k : Label} (t : {i,j,k} ∈ A.tiles) :
    chord Y i j < side ∨ chord Y j k < side ∨ chord Y k i < side := g.short i j k t

theorem neighbour (hy : minimizes Y) {A : Faceted Y} (g : Ready26 A) {i j : Label} (ij : i ≠ j)
    (h : chord Y i j ≤ common) : ∃ k, A.Edge i k ∧ A.Edge j k := common_of_min hy g ij h

theorem counts {A : Faceted Y} (g : Ready26 A) : A.edges.card = edges ∧ A.tiles.card = faces := ⟨g.edges,g.tiles⟩

theorem degrees (hy : minimizes Y) {A : Faceted Y} (g : Ready26 A) (i : Label) :
    4 ≤ (A.neighbors i).card ∧ (A.neighbors i).card ≤ 8 :=
  ⟨g.four i,degree26 A hy (bounds_of_ceiling hy (low_of_min hy)) g i⟩

theorem eights_le (hy : minimizes Y) {A : Faceted Y} (g : Ready26 A) :
    (univ.filter fun i => (A.neighbors i).card = 8).card ≤ eights :=
  eights26 A hy (bounds_of_ceiling hy (low_of_min hy)) g
    (degree26 A hy (bounds_of_ceiling hy (low_of_min hy)) g)
end T26.Order
