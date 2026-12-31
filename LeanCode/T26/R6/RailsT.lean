module
public import T26.R6.RailsT0
public import T26.R6.RailsT1

@[expose] public section
namespace T26.Wide.T
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem lineOK : Walk (tray.line plan) 0 221 :=
  lineChunk0 |>.join lineChunk1
end T26.Wide.T
