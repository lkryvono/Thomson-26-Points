module
meta import T26Reader
public import T26.Twin.VBill

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000
namespace T26.Twin.Search.Packed.Star
noncomputable section

theorem linked (t : Tables26) (s : State26) (x : Star26) (p : Move26) :
    tw_smoothBill t s x p = tw_variableBill t s x p (nat_lit 4294967295) := by kernel_rfl

theorem billRel (t : Tables26) (b : Size26) (d : Data26) (s : State26) :
    (computeBill t b d s).bad = (input t b d s).err ∧
    (computeBill t b d s).key = (input t b d s).key := by
  unfold computeBill
  rw [tw_smoothPrice,linked]
  let x := billInputs b d
  let a := input t b d s
  exact ⟨(errorNet t (spreadStars s b) b.terms x.todo x.first x.second x.fee _ _).trans (viaErr a),
    (keyNet t (spreadStars s b) b.terms x.todo x.first x.second x.fee _ _).trans (viaKey a)⟩
end
end T26.Twin.Search.Packed.Star
