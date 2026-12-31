module
meta import T26Reader
public import T26.Twin.RootWords

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace T26.Twin.Search.Packed
noncomputable section

def fanStart (n : Nat) (d : Data26) : Run26 :=
  ⟨fan26 n d.root, root26 0, d.tree, 0⟩
def fanEnd (n : Nat) (t : Tables26) (b : Size26) (d : Data26) :=
  runFrom t (fanStart n d) b.levels
end
end T26.Twin.Search.Packed
