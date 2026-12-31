module
public import T26.Rail26A
public import T26.Rail26B
public import T26.Rail26C
@[expose] public section
open T26 T26.Labels G16.Red
namespace X3
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000
structure Pages : Prop where
  a : Full fastLookup point G16.ProdA.whole
  b : Full fastLookup point G16.ProdB.whole
  c : Full fastLookup point G16.ProdC.whole
  x : Trial.All RailA.item 0 G16.ProdA.whole.dim
  y : Trial.All RailB.item 0 G16.ProdB.whole.dim
  z : Trial.All RailC.item 0 G16.ProdC.whole.dim
  edge : Bind.every B.test 72=true
  near : Bind.every C.test 72=true
theorem Pages.grid (p : Pages) : Checks := ⟨p.a,RailA.certify p.x⟩
theorem Pages.tableB (p : Pages) : ∃ q T, TableOK edge1 q T :=
  B.prices ⟨p.b,RailB.certify p.y,p.edge⟩
theorem Pages.tableC (p : Pages) : ∃ q T, TableOK nearA q T :=
  C.prices ⟨p.c,RailC.certify p.z,p.near⟩
end
end X3
