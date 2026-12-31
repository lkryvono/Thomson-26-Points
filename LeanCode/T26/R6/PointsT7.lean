module
public import T26.Certificates.R6.BankT
import all T26.Certificates.R6.BankT

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem point6720 : Walk (tray.point plan) 6720 6816 := batch_ok (a:=6720) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6816 : Walk (tray.point plan) 6816 6912 := batch_ok (a:=6816) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point6912 : Walk (tray.point plan) 6912 7008 := batch_ok (a:=6912) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7008 : Walk (tray.point plan) 7008 7104 := batch_ok (a:=7008) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7104 : Walk (tray.point plan) 7104 7200 := batch_ok (a:=7104) (n:=96) (f:=tray.point plan) (by decide +kernel)
theorem point7200 : Walk (tray.point plan) 7200 7293 := batch_ok (a:=7200) (n:=93) (f:=tray.point plan) (by decide +kernel)
theorem pointChunk7 : Walk (tray.point plan) 6720 7293 :=
  point6720 |>.join point6816 |>.join point6912 |>.join point7008 |>.join point7104 |>.join point7200
end T26.Wide.T
