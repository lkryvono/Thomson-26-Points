module
public import T26.R6.CoverT0
public import T26.R6.CoverT1
public import T26.R6.CoverT2
public import T26.R6.CoverT3
public import T26.R6.CoverT4

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem regionAll : Walk (forest.check) 0 3375 :=
  regionSub0 |>.join regionSub1 |>.join regionSub2 |>.join regionSub3 |>.join regionSub4
end T26.Wide.T
