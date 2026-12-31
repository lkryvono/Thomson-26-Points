module
public import T26.Certificates.R6.BankT
import all T26.Certificates.R6.BankT

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem line192 : Walk (tray.line plan) 192 200 := batch_ok (a:=192) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line200 : Walk (tray.line plan) 200 208 := batch_ok (a:=200) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line208 : Walk (tray.line plan) 208 216 := batch_ok (a:=208) (n:=8) (f:=tray.line plan) (by decide +kernel)
theorem line216 : Walk (tray.line plan) 216 221 := batch_ok (a:=216) (n:=5) (f:=tray.line plan) (by decide +kernel)
theorem lineChunk1 : Walk (tray.line plan) 192 221 :=
  line192 |>.join line200 |>.join line208 |>.join line216
end T26.Wide.T
