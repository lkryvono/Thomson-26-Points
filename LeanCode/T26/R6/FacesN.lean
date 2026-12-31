module
import all T26.R6.TreesN
import all T26.Certificates.R6.BankN
public import T26.R6.PayN
public import T26.R6.CoverN
public import T26.R6.PassedN
public import T26.R6.VerifiedN

@[expose] public section
namespace T26.Wide.N
open Rims CAP
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
theorem continuous : Faces B.plane :=
  Forest.finish (F:=forest) (D:=plan) ⟨ready,passed,cuboidAll⟩ regionAll
    (data.validL (L:=plan.L.len) (by change 1.144 - Face.C ≤ (2230000000:ℝ) / Face.P16.S;norm_num [Face.C,Face.P16.S]) raw basic safe) baseline
end T26.Wide.N
