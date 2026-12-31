module
public import T26.R6.TreesN
import all T26.R6.TreesN

@[expose] public section
namespace T26.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboid1152 : Walk (forest.pay plan) 1152 1248 := batch_ok (a:=1152) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid1248 : Walk (forest.pay plan) 1248 1295 := batch_ok (a:=1248) (n:=47) (f:=forest.pay plan) (by decide +kernel)
theorem cuboidSub1 : Walk (forest.pay plan) 1152 1295 :=
  cuboid1152 |>.join cuboid1248
end T26.Wide.N
