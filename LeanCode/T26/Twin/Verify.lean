module
meta import T26Reader
public import T26.Twin.Pins
public import T26.Twin.Matrix

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
namespace T26.Twin.Search.Packed
noncomputable section
def args (w b x l c : Nat) : Hints26 := ⟨w,ones26 w,b,x,l,c⟩
variable (t : Tables26) (s : State26) (w b x l c : Nat) (a : Move26)
theorem rev0 : (tw_pinT t s (args w b x l c) a).q0 = revs w s 0 := by rfl
theorem rev26 : (tw_pinT t s (args w b x l c) a).h0 = revs w s 31 := by rfl
theorem d3 : (tw_pinD t s (args w b x l c) a).q0 = threshold (degree w s) 3 := by rfl
theorem d8 : (tw_pinD t s (args w b x l c) a).q5 = threshold (degree w s) 8 := by rfl
theorem t26zero (ok : (tw_branch26 t s (args w b x l c) a).bad = 0) : revs w s 31 = 0 := by
  rw [←rev26 t s w b x l c a]
  rw [tw_smoothEq] at ok
  let L {u v : Nat} (h : Nat.lor u v = 0) := (Nat.or_eq_zero_iff.mp h).1
  let R {u v : Nat} (h : Nat.lor u v = 0) := (Nat.or_eq_zero_iff.mp h).2
  exact R (L (L (L (L (L (L (L (L (L (L (L (ok))))))))))))
end
end T26.Twin.Search.Packed
