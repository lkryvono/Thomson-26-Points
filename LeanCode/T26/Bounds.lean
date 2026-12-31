module
public import T26.Side26
public import T26.Longest26
public import T26.Exposure26

@[expose] public section
namespace T26
open Two

theorem bounds_of_ceiling {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U) : Bounds26 Y :=
  ⟨separation26 hy hu, support26 hy hu, exposure26 hy hu, longest26 hy hu, side16_26 hy hu⟩

theorem p3 (Y : Config) (hy : minimizes Y) (_ : stationary Y) (h : energy Y < 265.133326318) : Bounds26 Y :=
  bounds_of_ceiling hy (by unfold Two.U; linarith)
end T26

-- The local theorem audit includes private lemmas.
