module
public import T26.Certificates.R6.BankT
import all T26.Certificates.R6.BankT

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pickup96 : Walk (tray.pickup plan) 96 100 := batch_ok (a:=96) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup100 : Walk (tray.pickup plan) 100 104 := batch_ok (a:=100) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup104 : Walk (tray.pickup plan) 104 108 := batch_ok (a:=104) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup108 : Walk (tray.pickup plan) 108 112 := batch_ok (a:=108) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup112 : Walk (tray.pickup plan) 112 116 := batch_ok (a:=112) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup116 : Walk (tray.pickup plan) 116 120 := batch_ok (a:=116) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup120 : Walk (tray.pickup plan) 120 124 := batch_ok (a:=120) (n:=4) (f:=tray.pickup plan) (by decide +kernel)
theorem pickup124 : Walk (tray.pickup plan) 124 126 := batch_ok (a:=124) (n:=2) (f:=tray.pickup plan) (by decide +kernel)
theorem pickupChunk1 : Walk (tray.pickup plan) 96 126 :=
  pickup96 |>.join pickup100 |>.join pickup104 |>.join pickup108 |>.join pickup112 |>.join pickup116 |>.join pickup120 |>.join pickup124
end T26.Wide.T
