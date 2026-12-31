module
public import T26.R6.KeysN0

@[expose] public section
namespace T26.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem pickupOK : Walk (tray.pickup plan) 0 50 :=
  pickupChunk0
end T26.Wide.N
