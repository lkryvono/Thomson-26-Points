module
public import T26.Assembled26
public import T26.FacesPaid
public import T26.Label26B
public import T26.Label26C
@[expose] public section
open T26 T26.Lanes
namespace X3
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open T26.Labels T26.Census T26.Assembly T26.Search T26.CaseGeometry
theorem pages26 : Pages :=
  ⟨completeA,checkedPagesB,checkedPagesC,RailA.complete,
    RailB.checkedSegmentsB,RailC.checkedSegmentsC,B.transferAll,C.transferAll⟩
theorem contracts26 {s : Plan} (f : SetFloor) (g : SetFloorL s) (i : SetFold)
    (j : SetFoldL) : Certificates s ∧ (∃ q T, TableOK edge1 q T) ∧ (∃ q T, TableOK nearA q T) :=
  ⟨assembled pages26 f g i j,pages26.tableB,pages26.tableC⟩
