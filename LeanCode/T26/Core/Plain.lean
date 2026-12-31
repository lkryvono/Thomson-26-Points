module
meta import T26Reader
public import T26.Restore

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
restore "Plain.01.bin" branch26 plainEq
restore "Plain.02.bin" bill26 plainBillEq
