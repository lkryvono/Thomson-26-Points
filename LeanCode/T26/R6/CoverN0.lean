module
public import T26.R6.TreesN
import all T26.R6.TreesN

@[expose] public section
namespace T26.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region0 : Walk (forest.check) 0 27 := batch_ok (a:=0) (n:=27) (f:=forest.check) (by decide +kernel)
theorem region27 : Walk (forest.check) 27 35 := batch_ok (a:=27) (n:=8) (f:=forest.check) (by decide +kernel)
theorem region35 : Walk (forest.check) 35 99 := batch_ok (a:=35) (n:=64) (f:=forest.check) (by decide +kernel)
theorem region99 : Walk (forest.check) 99 252 := batch_ok (a:=99) (n:=153) (f:=forest.check) (by decide +kernel)
theorem region252 : Walk (forest.check) 252 254 := batch_ok (a:=252) (n:=2) (f:=forest.check) (by decide +kernel)
theorem region254 : Walk (forest.check) 254 268 := batch_ok (a:=254) (n:=14) (f:=forest.check) (by decide +kernel)
theorem region268 : Walk (forest.check) 268 328 := batch_ok (a:=268) (n:=60) (f:=forest.check) (by decide +kernel)
theorem region328 : Walk (forest.check) 328 491 := batch_ok (a:=328) (n:=163) (f:=forest.check) (by decide +kernel)
theorem region491 : Walk (forest.check) 491 566 := batch_ok (a:=491) (n:=75) (f:=forest.check) (by decide +kernel)
theorem region566 : Walk (forest.check) 566 758 := batch_ok (a:=566) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region758 : Walk (forest.check) 758 950 := batch_ok (a:=758) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region950 : Walk (forest.check) 950 1142 := batch_ok (a:=950) (n:=192) (f:=forest.check) (by decide +kernel)
theorem regionSub0 : Walk (forest.check) 0 1142 :=
  region0 |>.join region27 |>.join region35 |>.join region99 |>.join region252 |>.join region254 |>.join region268 |>.join region328 |>.join region491 |>.join region566 |>.join region758 |>.join region950
end T26.Wide.N
