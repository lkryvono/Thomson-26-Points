module
public import T26.Certificates.R6.TreesT
import all T26.Certificates.R6.TreesT

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region0 : Walk (forest.check) 0 23 := batch_ok (a:=0) (n:=23) (f:=forest.check) (by decide +kernel)
theorem region23 : Walk (forest.check) 23 27 := batch_ok (a:=23) (n:=4) (f:=forest.check) (by decide +kernel)
theorem region27 : Walk (forest.check) 27 41 := batch_ok (a:=27) (n:=14) (f:=forest.check) (by decide +kernel)
theorem region41 : Walk (forest.check) 41 54 := batch_ok (a:=41) (n:=13) (f:=forest.check) (by decide +kernel)
theorem region54 : Walk (forest.check) 54 130 := batch_ok (a:=54) (n:=76) (f:=forest.check) (by decide +kernel)
theorem region130 : Walk (forest.check) 130 248 := batch_ok (a:=130) (n:=118) (f:=forest.check) (by decide +kernel)
theorem region248 : Walk (forest.check) 248 252 := batch_ok (a:=248) (n:=4) (f:=forest.check) (by decide +kernel)
theorem region252 : Walk (forest.check) 252 253 := batch_ok (a:=252) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region253 : Walk (forest.check) 253 254 := batch_ok (a:=253) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region254 : Walk (forest.check) 254 263 := batch_ok (a:=254) (n:=9) (f:=forest.check) (by decide +kernel)
theorem region263 : Walk (forest.check) 263 265 := batch_ok (a:=263) (n:=2) (f:=forest.check) (by decide +kernel)
theorem region265 : Walk (forest.check) 265 268 := batch_ok (a:=265) (n:=3) (f:=forest.check) (by decide +kernel)
theorem regionSub0 : Walk (forest.check) 0 268 :=
  region0 |>.join region23 |>.join region27 |>.join region41 |>.join region54 |>.join region130 |>.join region248 |>.join region252 |>.join region253 |>.join region254 |>.join region263 |>.join region265
end T26.Wide.T
