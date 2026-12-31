module
meta import T26Reader
public import T26.RestoreNat
public import T26.Twin.Pins
public import T26.Twin.Signals

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
resumeNat "Keys.01.bin" tw_leftEnd26 tw_endRestore
resumeNat "Keys.02.bin" tw_options26 tw_optRestore
