module
public import T26.Certificates.Segment.Segment26BJ0
public import T26.TiltFinish
public import T26.BindWindow
public import T26.Certificates.Labeledge.Labeledge1
import all T26.Certificates.Labeledge.Labeledge1
import all T26.Tariff26B
@[expose] public section
open T26 T26.Axes T26.Labels T26.Labels.Bind G16.ProdB
namespace X3.B
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def base : Axes.Source := ⟨Outer26Pedge.tab,⟨2300000000,by decide⟩,Segment26BJ0.data,Segment26BJ0.zone,fun x y =>
    if value x ≤ 9649843750 ∧ 9655703125 ≤ value y ∧ 5859375 < value y-value x then
      .two 9649843750 .one (.two 9655703125 .one .one)
    else .one⟩
theorem headOK : (base.health && base.outer.baseline (edge1.base+2651333270000) &&
   base.limits edge1.B .one .one) = true := by decide +kernel
theorem wageEq (i : ℕ) (h : i < 8) : edge1.W i = Axes.wage whole.stock.W i := by
  interval_cases i <;> decide +kernel
def test := part edge1Block whole.stock.T
theorem pilot : test 6 = true := by decide +kernel
def Checks := G16.Red.Full G16.Red.fastLookup G16.Red.point whole ∧ whole.Certified Segment26BJ0.src ∧
  Bind.every test 72 = true
theorem prices (h : Checks) : ∃ q T, TableOK edge1 q T := by
  have a := whole.stock.table_ok base edge1.B edge1.base (l:=.one) (u:=.one)
    ⟨headOK,G16.Red.done h.1 h.2.1⟩
  exact ⟨_,_,Bind.transfer (b:=edge1Block) rfl wageEq (check_of_part h.2.2) a⟩
end
end X3.B
