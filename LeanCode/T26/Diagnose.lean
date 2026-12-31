module
meta import T26Reader
public import T26.ExtractBad
public import T26.Output

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace T26.Search.Packed
noncomputable section
variable (t : Tables26) (s : State26) (w b x l c : Nat) (p : Move26)
theorem eightRaw (ok : (branch26 t s (args w b x l c) p).bad = 0) :
    Nat.xor (pinD t s (args w b x l c) p).q5 (ones26 w*t.d8) = 0 := by
  rw [smoothEq] at ok
  extract26 ok "LLLLLLLLLLR"
end
end T26.Search.Packed
