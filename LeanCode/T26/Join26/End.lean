module
public import T26.Assembled26
public import T26.Maps26.Join
public import T26.BoxPay
public import T26.NetJoin
public import T26.OrderCheck

/-!
# The theorem for 26 points from its parts

`thomson26_of` is the theorem with its parts as hypotheses:

* `c : X3.Certificates (part T)`: every hull of a minimizer belongs to one of the 79 classes, and the search in its
  class ends in one of the triangulations of the list `T`; `X3.assembled` makes it from the price tables, the 117
  impossible classes, the searches of the 72 classes with at most one vertex of degree 8 and of the 28 classes with two;
* `sub`: the list `T` consists of triangulations of the classes in `Maps26`;
* `pages : X3.Pages`: the three price tables of the triangulations;
* `one`, `tree`, `paid`: the boxes, for the list `roster8` of the triangulations that the search leaves.
-/

@[expose] public section
set_option Elab.async false
noncomputable section
namespace T26.Join26
open CaseGeometry Assembly Assembly.Production Labels Labels.Routing T26.NetPaid

/-- The boxes use the net of the spherical cap and no other hypothesis. -/
theorem net : NetOK := fun h => Ball.Cert.Packed.hasNet h

/-- The plan of `Maps26` with the terminals `T`. -/
def part (T : List ℕ) : Plan := {Maps26.plan with terminals := fun i => i ∈ T}

theorem thomson26_of {T : List ℕ} (c : X3.Certificates (part T))
    (sub : ∀ i ∈ T, ∃ l ∈ Maps26.classes, i ∈ l) (pages : X3.Pages)
    (one : ∀ s ∈ Maps26.singles, s ∈ roster8.map Prod.fst)
    (tree : ∀ s ∈ Maps26.branches, s ∈ roster8.map Prod.fst)
    (paid : NetOK → Payments8) : Thomson26.Statement :=
  finish8 (part T) (fun _ h => h) c.counts (fun _ a live => c.all a live)
    (fun i h => by
      obtain ⟨l,hl,m⟩ := sub i h
      exact route Maps26.good (endPlan8 ⟨∅,∅,∅,∅,∅⟩) i (Maps26.inside one tree hl i m))
    (labels (endPlan8 ⟨∅,∅,∅,∅,∅⟩) Maps26.lists pages.tableB pages.tableC) (paid net)
end T26.Join26
end
