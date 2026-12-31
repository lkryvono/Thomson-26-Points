module
meta import T26Reader
public import T26.Build
public import T26.Output
public import T26.Layout

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace T26.Search.Packed
noncomputable section

theorem optionsRaw (t : Tables26) (s : State26) (w b x l c : Nat) (p : Move26) :
    options26 t s (args w b x l c) p = (form t s (args w b x l c) p).options t := by
  unfold form
  rewrite [optRestore,endRestore]
  rewrite [←simOptions]
  refine Eq.trans ?_ (varOpts t s w b x l c p (endPlain t s (args w b x l c) p) 4294967295)
  kernel_rfl
end
end T26.Search.Packed
