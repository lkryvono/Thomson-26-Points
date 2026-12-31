module
meta import T26Reader
public import T26.Twin.Inline

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T26.Twin.Search.Packed
noncomputable section
theorem postLink (t : Tables26) (s : State26) (h : Hints26) (p : Move26) :
    tw_smooth26 t s h p = tw_varPost t s h p (tw_endPlain t s h p) (nat_lit 4294967295) := by
  inline_gate
end
end T26.Twin.Search.Packed
