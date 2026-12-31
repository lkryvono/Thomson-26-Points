module
public import T26.Plain
public import T26.Certificates.Labeledge.Labeledge1
import all T26.Certificates.Labeledge.Labeledge1
@[expose] public section
namespace T26.Labels
set_option maxHeartbeats 0
set_option maxRecDepth 22000
def edge1Plain : Plain.Table where
  base := -53318055777
  W i := (22228957314478144883035880593879448541088481352433038799319782601328678703749227863569046210356 >>> (40*i))%1099511627776
  B := ⟨1467708808,2467767400,4339015896,6103443320⟩
  price := Plain.read edge1Block
end T26.Labels
