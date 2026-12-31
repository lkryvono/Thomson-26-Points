module
public import T26.Orient261All
public import T26.Ranks261All
public import T26.GVisit261All
public import T26.G2Lane
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace Metal261
open X3.Registry
theorem ledgerOK : Ledger scheme store back 6399 5 :=
  ⟨valid,visits,covered,ranked⟩
