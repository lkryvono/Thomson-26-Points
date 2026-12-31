module
public import T26.Certificates.Segment.Segment26CJ0
public import T26.TiltFinish
public import T26.BindWindow
public import T26.Certificates.LabelnearA.LabelnearA
import all T26.Certificates.LabelnearA.LabelnearA
import all T26.Tariff26C
@[expose] public section
open T26 T26.Axes T26.Labels T26.Labels.Bind G16.ProdC
namespace X3.C
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def base : Axes.Source := ⟨Outer26Pnear.tab,⟨2300000000,by decide⟩,Segment26CJ0.data,Segment26CJ0.zone,fun x y =>
    if value x ≤ 9655703125 ∧ 9661562500 ≤ value y ∧ 5859375 < value y-value x then
      .two 9655703125 .one (.two 9661562500 .one .one)
    else .one⟩
theorem headOK : (base.health && base.outer.baseline (nearA.base+2651333270000) &&
   base.limits nearA.B .one .one) = true := by decide +kernel
theorem wageEq (i : ℕ) (h : i < 8) : nearA.W i = Axes.wage whole.stock.W i := by
  interval_cases i <;> decide +kernel
def test := part nearABlock whole.stock.T
theorem pilot : test 6 = true := by decide +kernel
def Checks := G16.Red.Full G16.Red.fastLookup G16.Red.point whole ∧ whole.Certified Segment26CJ0.src ∧
  Bind.every test 72 = true
theorem prices (h : Checks) : ∃ q T, TableOK nearA q T := by
  have a := whole.stock.table_ok base nearA.B nearA.base (l:=.one) (u:=.one)
    ⟨headOK,G16.Red.done h.1 h.2.1⟩
  exact ⟨_,_,Bind.transfer (b:=nearABlock) rfl wageEq (check_of_part h.2.2) a⟩
end
end X3.C
