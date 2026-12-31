module
public import T26.RadReal
public import T26.R6.Pair26

@[expose] public section
namespace T26.One
open CaseGeometry
theorem pairTest_of_min {Y : Config} {A : Faceted Y} (hy : minimizes Y) (b : Bounds26 Y) (g : Ready26 A) : PairTest A :=
  T26.common_for_classify A hy b g
end T26.One
