module
public import T26.QuadConclude
public import T26.QuadDone
public import T26.Bounds
public import T26.OrbitValues

@[expose] public section
namespace T26
open CaseGeometry

theorem test2_26 {Y : Config} (hy : minimizes Y) (A : Faceted Y)
    (g : Face.Geometry A) : A.Test2 := by
  have hu : energy Y ≤ Two.U := (Orbit.minimum_ceiling hy).le.trans (by norm_num [Two.U])
  letI : Quad.ShortSides A := ⟨fun _ _ _ => side16_on_tiles A (bounds_of_ceiling hy hu)⟩
  exact Quad.test2_of Quad.proof26 hu g
end T26

-- The local theorem audit includes private lemmas.
