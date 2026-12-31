module
meta import T26Reader
public import T26.RestoreNat
public import T26.Pins
public import T26.Signals

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000
resumeNat "Keys.01.bin" leftEnd26 endRestore
resumeNat "Keys.02.bin" options26 optRestore
