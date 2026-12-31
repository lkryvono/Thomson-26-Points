module
meta import T26Reader
public import T26.Sums
public import T26.Stubs

@[expose] public section
set_option linter.unusedSimpArgs false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
namespace T26.Search.Packed
noncomputable section
variable (t : Tables26) (s : State26) (w b x l c : Nat) (p : Move26) (A B C H : Nat)
theorem stepwh : partwh t s (args w b x l c) p A B C H = (Edit.mk s w A B C H).wh := by
  simp only [Edit.lt,Edit.back,Edit.out,Edit.wh,Edit.other,sel,agg4,agg31,agg32]
  kernel_rfl
theorem stepother : partother t s (args w b x l c) p A B C H = (Edit.mk s w A B C H).other := by
  simp only [Edit.lt,Edit.back,Edit.out,Edit.wh,Edit.other,sel,agg4,agg31,agg32]
  kernel_rfl
theorem stepqa : partqa t s (args w b x l c) p A B C H = sel w 31 A (rows s) := by
  rewrite [sel,agg31]
  kernel_rfl
theorem stepta : partta t s (args w b x l c) p A B C H = sel w 32 A (revs w s) := by
  rewrite [sel,agg32]
  kernel_rfl
