module
public import T26.Patches26B
public import T26.Ledger26B
public import T26.PayRows26B
@[expose] public section
open T26 T26.Lanes
namespace X3
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open T26.Labels
theorem labelB  : ∃ q T, TableOK edge1 q T :=
  B.prices ⟨checkedPagesB,RailB.certify (RailB.checkedSegmentsB),B.transferAll⟩
