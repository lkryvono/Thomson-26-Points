module
public import T26.R6.PayN0
public import T26.R6.PayN1

@[expose] public section
namespace T26.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboidAll : Walk (forest.pay plan) 0 1295 :=
  cuboidSub0 |>.join cuboidSub1
end T26.Wide.N
