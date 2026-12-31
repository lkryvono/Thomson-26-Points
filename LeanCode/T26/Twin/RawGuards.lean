module
meta import T26Reader
public import T26.Twin.SimInsert
public import T26.Twin.Post

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 24000
namespace T26.Twin.Search.Packed
noncomputable section

def Checked (d : Edit) (t : Tables26) (l : Nat) (u : State26) : Prop :=
  (∀ k, k<4 → holes u k = d.insert l k) ∧ (u.bad=0 →
    d.checkEdge = 0 ∧ d.live t &&& d.checkSplit l = 0)

def CheckedM (d : Sim) (t : Tables26) (l : Nat) (u : State26) : Prop :=
  (∀ k, k<4 → holes u k = d.insert l k) ∧ (u.bad=0 →
    d.checkEdge = 0 ∧ d.live t &&& d.checkSplit l = 0)

theorem specialized (d : Edit) (t : Tables26) (l : Nat) (u : State26)
    (q : CheckedM (Sim.mk d 4294967295) t l u) : Checked d t l u := by
  unfold CheckedM at q
  simp only [sameInsert,sameCheck,sameLive,sameSplit] at q
  exact q

variable (t : Tables26) (s : State26) (w b x l c : Nat) (p : Move26) (A M : Nat)

theorem fourAll : ∀ k, k<4 → holes (tw_varPost t s (args w b x l c) p A M) k =
    (pointSim s w b x c A M).insert l k := by
  iterate 4
    apply upto
    · kernel_rfl
  intros
  omega

theorem varChecked : CheckedM (pointSim s w b x c A M) t l (tw_varPost t s (args w b x l c) p A M) := by
  refine ⟨fourAll _ _ _ _ _ _ _ _ _ _,?_⟩
  intro ok
  constructor
  · extract26 ok "LLLLLLLLLR"
  · extract26 ok "LLR"

end
end T26.Twin.Search.Packed
