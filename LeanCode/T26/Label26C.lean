module
public import T26.Patches26C
public import T26.Ledger26C
public import T26.PayRows26C
@[expose] public section
open T26 T26.Lanes
namespace X3
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open T26.Labels
theorem labelC  : ∃ q T, TableOK nearA q T :=
  C.prices ⟨checkedPagesC,RailC.certify (RailC.checkedSegmentsC),C.transferAll⟩
