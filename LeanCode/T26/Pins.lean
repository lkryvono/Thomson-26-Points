module
meta import T26Reader
public import T26.Restore
public import T26.Extract

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
restore "Pins.02.bin" branch26 smoothEq
abbrev26 "Pins.01.bin"
