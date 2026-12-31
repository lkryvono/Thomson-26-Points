module
meta import T26Reader
public import T26.Twin.Build
public import T26.Twin.Output
public import T26.Twin.Layout

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace T26.Twin.Search.Packed
noncomputable section

theorem optionsRaw (t : Tables26) (s : State26) (w b x l c : Nat) (p : Move26) :
    tw_options26 t s (args w b x l c) p = (form t s (args w b x l c) p).options t := by
  unfold form
  rewrite [tw_optRestore,tw_endRestore]
  rewrite [←simOptions]
  refine Eq.trans ?_ (varOpts t s w b x l c p (tw_endPlain t s (args w b x l c) p) 4294967295)
  kernel_rfl
end
end T26.Twin.Search.Packed
