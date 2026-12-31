module
public import T26.Certificates.R6.TreesT
import all T26.Certificates.R6.TreesT

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region727 : Walk (forest.check) 727 730 := batch_ok (a:=727) (n:=3) (f:=forest.check) (by decide +kernel)
theorem region730 : Walk (forest.check) 730 740 := batch_ok (a:=730) (n:=10) (f:=forest.check) (by decide +kernel)
theorem region740 : Walk (forest.check) 740 757 := batch_ok (a:=740) (n:=17) (f:=forest.check) (by decide +kernel)
theorem region757 : Walk (forest.check) 757 949 := batch_ok (a:=757) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region949 : Walk (forest.check) 949 1141 := batch_ok (a:=949) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1141 : Walk (forest.check) 1141 1333 := batch_ok (a:=1141) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1333 : Walk (forest.check) 1333 1525 := batch_ok (a:=1333) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1525 : Walk (forest.check) 1525 1717 := batch_ok (a:=1525) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1717 : Walk (forest.check) 1717 1909 := batch_ok (a:=1717) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1909 : Walk (forest.check) 1909 2101 := batch_ok (a:=1909) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2101 : Walk (forest.check) 2101 2293 := batch_ok (a:=2101) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2293 : Walk (forest.check) 2293 2485 := batch_ok (a:=2293) (n:=192) (f:=forest.check) (by decide +kernel)
theorem regionSub3 : Walk (forest.check) 727 2485 :=
  region727 |>.join region730 |>.join region740 |>.join region757 |>.join region949 |>.join region1141 |>.join region1333 |>.join region1525 |>.join region1717 |>.join region1909 |>.join region2101 |>.join region2293
end T26.Wide.T
