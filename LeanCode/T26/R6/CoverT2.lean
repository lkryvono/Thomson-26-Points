module
public import T26.Certificates.R6.TreesT
import all T26.Certificates.R6.TreesT

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem region499 : Walk (forest.check) 499 501 := batch_ok (a:=499) (n:=2) (f:=forest.check) (by decide +kernel)
theorem region501 : Walk (forest.check) 501 503 := batch_ok (a:=501) (n:=2) (f:=forest.check) (by decide +kernel)
theorem region503 : Walk (forest.check) 503 504 := batch_ok (a:=503) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region504 : Walk (forest.check) 504 505 := batch_ok (a:=504) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region505 : Walk (forest.check) 505 509 := batch_ok (a:=505) (n:=4) (f:=forest.check) (by decide +kernel)
theorem region509 : Walk (forest.check) 509 514 := batch_ok (a:=509) (n:=5) (f:=forest.check) (by decide +kernel)
theorem region514 : Walk (forest.check) 514 530 := batch_ok (a:=514) (n:=16) (f:=forest.check) (by decide +kernel)
theorem region530 : Walk (forest.check) 530 611 := batch_ok (a:=530) (n:=81) (f:=forest.check) (by decide +kernel)
theorem region611 : Walk (forest.check) 611 723 := batch_ok (a:=611) (n:=112) (f:=forest.check) (by decide +kernel)
theorem region723 : Walk (forest.check) 723 724 := batch_ok (a:=723) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region724 : Walk (forest.check) 724 725 := batch_ok (a:=724) (n:=1) (f:=forest.check) (by decide +kernel)
theorem region725 : Walk (forest.check) 725 727 := batch_ok (a:=725) (n:=2) (f:=forest.check) (by decide +kernel)
theorem regionSub2 : Walk (forest.check) 499 727 :=
  region499 |>.join region501 |>.join region503 |>.join region504 |>.join region505 |>.join region509 |>.join region514 |>.join region530 |>.join region611 |>.join region723 |>.join region724 |>.join region725
end T26.Wide.T
