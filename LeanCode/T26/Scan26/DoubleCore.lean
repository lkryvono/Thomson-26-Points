module
meta import T26Reader
public import T26.Scan26.DoublePool

set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open T26.Search T26.Twin.Search T26.Twin.Search.Packed T26.Twin.Search.Packed.Wild
namespace T26.Twin.Search.Packed.Pilot.Batch

@[expose] public section
noncomputable section
def profile (a b e : Nat) : Tables26 :=
  let f := 12+b+2*e-2*a
  ⟨a,f,nPoints-(a+b+e+f),b,e⟩
def dataView (a : Advice) : T26.Search.Packed.Wild.Advice :=
  ⟨a.route,a.stages,a.cuts,a.tape,a.lg,⟨a.cost.rates,a.cost.base,a.cost.stride⟩⟩
theorem dispatch (t : Tables26) (which : ¬t.d8≤1)
    (b : Size26) (d : Data26) (a : Advice) (z code : Nat) (l : List Ticket)
    (ready : ReadyHeader d.root) (left : first t b d a z code l=0)
    (right : second t b d a z l=0) :
    Proved t (offer b d a code l) := by
  intro Ω atlas due links
  have main := @T26.Search.Packed.Unified.accepted t Ω b d (dataView a) z code l
  simp only [T26.Search.Packed.Unified.first,T26.Search.Packed.Unified.second,
    T26.Search.Packed.Unified.Contract,T26.Search.Packed.Unified.Root,
    T26.Search.Packed.Unified.Links,if_neg which] at main
  exact main ⟨atlas,due⟩ ready left right links
end
end

end T26.Twin.Search.Packed.Pilot.Batch
