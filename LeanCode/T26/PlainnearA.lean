module
public import T26.Plain
public import T26.Certificates.LabelnearA.LabelnearA
import all T26.Certificates.LabelnearA.LabelnearA
@[expose] public section
namespace T26.Labels
set_option maxHeartbeats 0
set_option maxRecDepth 22000
def nearAPlain : Plain.Table where
  base := -51760220888
  W i := (22150784891342219360724280943809044915261777310124725740484126716135945188158588451119716756400 >>> (40*i))%1099511627776
  B := ⟨1447272184,2633067928,4407189776,6034291200⟩
  price := Plain.read nearABlock
end T26.Labels
