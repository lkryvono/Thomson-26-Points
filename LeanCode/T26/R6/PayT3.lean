module
public import T26.Certificates.R6.TreesT
import all T26.Certificates.R6.TreesT

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem cuboid3456 : Walk (forest.pay plan) 3456 3552 := batch_ok (a:=3456) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3552 : Walk (forest.pay plan) 3552 3648 := batch_ok (a:=3552) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3648 : Walk (forest.pay plan) 3648 3744 := batch_ok (a:=3648) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3744 : Walk (forest.pay plan) 3744 3840 := batch_ok (a:=3744) (n:=96) (f:=forest.pay plan) (by decide +kernel)
theorem cuboid3840 : Walk (forest.pay plan) 3840 3932 := batch_ok (a:=3840) (n:=92) (f:=forest.pay plan) (by decide +kernel)
theorem cuboidSub3 : Walk (forest.pay plan) 3456 3932 :=
  cuboid3456 |>.join cuboid3552 |>.join cuboid3648 |>.join cuboid3744 |>.join cuboid3840
end T26.Wide.T
