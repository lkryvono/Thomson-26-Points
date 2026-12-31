module
meta import T26Reader
public import T26.Inline

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
namespace T26.Search.Packed
noncomputable section
theorem postLink (t : Tables26) (s : State26) (h : Hints26) (p : Move26) :
    smooth26 t s h p = varPost t s h p (endPlain t s h p) (nat_lit 4294967295) := by
  inline_gate
end
end T26.Search.Packed
