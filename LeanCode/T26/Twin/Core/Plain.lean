module
meta import T26Reader
public import T26.Restore

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
restore "Plain.01.bin" tw_branch26 tw_plainEq
restore "Plain.02.bin" tw_bill26 tw_plainBillEq
