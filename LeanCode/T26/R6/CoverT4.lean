module
public import T26.Certificates.R6.TreesT
import all T26.Certificates.R6.TreesT

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region2485 : Walk (forest.check) 2485 2677 := batch_ok (a:=2485) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2677 : Walk (forest.check) 2677 2869 := batch_ok (a:=2677) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2869 : Walk (forest.check) 2869 3061 := batch_ok (a:=2869) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3061 : Walk (forest.check) 3061 3253 := batch_ok (a:=3061) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3253 : Walk (forest.check) 3253 3375 := batch_ok (a:=3253) (n:=122) (f:=forest.check) (by decide +kernel)
theorem regionSub4 : Walk (forest.check) 2485 3375 :=
  region2485 |>.join region2677 |>.join region2869 |>.join region3061 |>.join region3253
end T26.Wide.T
