module
meta import T26Reader
public import T26.Defs

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
circuit26 "Base.bin"
