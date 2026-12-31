module
public import T26.R6.Perm
public import T26.R6.End4
public import T26.RealRoot

@[expose] public section

/-! The tree of boxes of one triangulation, and the statement that its root and its cuts are correct. -/
namespace T26.Assembly
noncomputable section

structure ProofTree where
  e : ℕ
  root : ℕ
  inv : Cert.Net.Inv
  lib : List Cert.Stamp
  branches : List (ℕ × Cert.Cut)
def Graphs (s : Plan) (tree : ℕ → ProofTree) :=
  ∀ c ∈ s.ends,
    let t := tree c
    One.labelsFit c t.e t.root = true ∧ Cert.Net.proveAll t.inv t.e t.root t.lib t.branches = true
end
end T26.Assembly
