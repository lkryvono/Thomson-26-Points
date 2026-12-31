module
public import T26.Orient260All
public import T26.Ranks260All
public import T26.GVisit260All
public import T26.G2Lane
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Metal260
open X3.Registry
theorem ledgerOK : Ledger scheme store back 1332 4 :=
  ⟨valid,visits,covered,ranked⟩
