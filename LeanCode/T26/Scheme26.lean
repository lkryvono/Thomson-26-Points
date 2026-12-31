module
public import T26.Fan17
public import T26.Gauge26
@[expose] public section
open T26
namespace Fold26
noncomputable section
abbrev add := Gauge.add
abbrev q := Gauge.Q
def scheme (p : Face.Price) (t : Face.P16.Tr) : FP.Fold :=
 ⟨p,fun i => [10608357555, 10849121268, 10953527291, 11134902872, 11239520135, 11417157260].getD i 0,t,Gauge.raw,add,q⟩
def sample := scheme ⟨0,fun _ => 0,0,0,0,0,0,0,0,0,0⟩ (fun _ _ => 0)
end
end Fold26
