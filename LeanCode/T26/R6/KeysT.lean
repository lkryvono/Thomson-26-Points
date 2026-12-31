module
public import T26.R6.KeysT0
public import T26.R6.KeysT1

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pickupOK : Walk (tray.pickup plan) 0 126 :=
  pickupChunk0 |>.join pickupChunk1
end T26.Wide.T
