module
public import T26.R6.PayT0
public import T26.R6.PayT1
public import T26.R6.PayT2
public import T26.R6.PayT3

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboidAll : Walk (forest.pay plan) 0 3932 :=
  cuboidSub0 |>.join cuboidSub1 |>.join cuboidSub2 |>.join cuboidSub3
end T26.Wide.T
