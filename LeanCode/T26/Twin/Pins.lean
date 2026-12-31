module
meta import T26Reader
public import T26.Restore
public import T26.Extract

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
restore "Pins.02.bin" tw_branch26 tw_smoothEq
abbrev26 "Pins.01.bin"
