module
public import T26.R6.TreesN
import all T26.R6.TreesN

@[expose] public section
namespace T26.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region1142 : Walk (forest.check) 1142 1334 := batch_ok (a:=1142) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1334 : Walk (forest.check) 1334 1526 := batch_ok (a:=1334) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1526 : Walk (forest.check) 1526 1718 := batch_ok (a:=1526) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1718 : Walk (forest.check) 1718 1910 := batch_ok (a:=1718) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region1910 : Walk (forest.check) 1910 2102 := batch_ok (a:=1910) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2102 : Walk (forest.check) 2102 2294 := batch_ok (a:=2102) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2294 : Walk (forest.check) 2294 2486 := batch_ok (a:=2294) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2486 : Walk (forest.check) 2486 2678 := batch_ok (a:=2486) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2678 : Walk (forest.check) 2678 2870 := batch_ok (a:=2678) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region2870 : Walk (forest.check) 2870 3062 := batch_ok (a:=2870) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3062 : Walk (forest.check) 3062 3254 := batch_ok (a:=3062) (n:=192) (f:=forest.check) (by decide +kernel)
theorem region3254 : Walk (forest.check) 3254 3375 := batch_ok (a:=3254) (n:=121) (f:=forest.check) (by decide +kernel)
theorem regionSub1 : Walk (forest.check) 1142 3375 :=
  region1142 |>.join region1334 |>.join region1526 |>.join region1718 |>.join region1910 |>.join region2102 |>.join region2294 |>.join region2486 |>.join region2678 |>.join region2870 |>.join region3062 |>.join region3254
end T26.Wide.N
