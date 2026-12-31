module
meta import T26Reader
public import T26.Twin.Sim

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000
namespace T26.Twin.Search.Packed
noncomputable section

def pointSim (s : State26) (w b x c a m : Nat) : Sim :=
  ⟨⟨s,w,a,b,Words.chosen w x,Words.hole w c⟩,m⟩
variable (t : Tables26) (s : State26) (w b x l c : Nat) (p : Move26) (A M : Nat)

theorem varOpts : tw_varcand t s (args w b x l c) p A M =
    (pointSim s w b x c A M).options t := by
  gate_match
end
end T26.Twin.Search.Packed
