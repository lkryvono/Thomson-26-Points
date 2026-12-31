module
public import T26.Plainedge1
public import T26.PlainnearA
public import T26.Quick
public import T26.MixNat
public import T26.Certificates.Maps26.Rest

/-!
# Every triangulation of the search has a certificate

`Fate s` says what happens to a triangulation with the code `s`: one of the two label tables excludes it, or it
belongs to one of the two lists of `Maps26.Rest` that are treated with edge lengths. `check` runs through a list
of codes and a list of certificates in parallel, so no code is written twice and no order has to be trusted.
-/

@[expose] public section
namespace Maps26
open T26.Labels

/-- Table (`true`: edge), then the numbers of the certificate. -/
inductive Cert where
  | plain (edge : Bool) (w e : Nat)
  | mix (edge : Bool) (d w e l : Nat)
  | rest (branch : Bool) (i : Nat)

def table (edge : Bool) : Plain.Table := bif edge then edge1Plain else nearAPlain

def one (s : Nat) : Cert → Bool
  | .plain b w e => Plain.quick (table b) ⟨s,w,e⟩
  | .mix b d w e l => Mix.priced (table b) ⟨s,d,w,e,l⟩
  | .rest b i => Nat.beq s ((bif b then branches else singles).getD i 0) && Nat.blt 0 s

def check : List Nat → List Cert → Bool
  | [], [] => true
  | s::ss, c::cs => one s c && check ss cs
  | _, _ => false

end Maps26
end
