module
public import T26.Certificates.R6.TreesT
import all T26.Certificates.R6.TreesT

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region268 : Walk (forest.check) 268 269 := batch_ok (a:=268) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region269 : Walk (forest.check) 269 280 := batch_ok (a:=269) (n:=11) (f:=forest.check) (by decide +kernel)
theorem region280 : Walk (forest.check) 280 284 := batch_ok (a:=280) (n:=4) (f:=forest.check) (by decide +kernel)
theorem region284 : Walk (forest.check) 284 295 := batch_ok (a:=284) (n:=11) (f:=forest.check) (by decide +kernel)
theorem region295 : Walk (forest.check) 295 385 := batch_ok (a:=295) (n:=90) (f:=forest.check) (by decide +kernel)
theorem region385 : Walk (forest.check) 385 485 := batch_ok (a:=385) (n:=100) (f:=forest.check) (by decide +kernel)
theorem region485 : Walk (forest.check) 485 488 := batch_ok (a:=485) (n:=3) (f:=forest.check) (by decide +kernel)
theorem region488 : Walk (forest.check) 488 489 := batch_ok (a:=488) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region489 : Walk (forest.check) 489 490 := batch_ok (a:=489) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region490 : Walk (forest.check) 490 493 := batch_ok (a:=490) (n:=3) (f:=forest.check) (by decide +kernel)
theorem region493 : Walk (forest.check) 493 494 := batch_ok (a:=493) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region494 : Walk (forest.check) 494 499 := batch_ok (a:=494) (n:=5) (f:=forest.check) (by decide +kernel)
theorem regionSub1 : Walk (forest.check) 268 499 :=
  region268 |>.join region269 |>.join region280 |>.join region284 |>.join region295 |>.join region385 |>.join region485 |>.join region488 |>.join region489 |>.join region490 |>.join region493 |>.join region494
end T26.Wide.T
