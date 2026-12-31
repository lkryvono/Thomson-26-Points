module
public import T26.Maps26.All
public import T26.X3Route
public import T26.Wrap8

/-!
# The certificates of the triangulations in the form of the final theorem

`lists` are the triangulations that one of the two label tables excludes; `good` holds by definition. `emit`: if
the search leads to a triangulation of one of its lists, then it is a terminal of the plan, provided that the
lists `singles` and `branches` belong to the end points `ends`.
-/

@[expose] public section
noncomputable section
namespace Maps26
open T26 T26.CaseGeometry T26.Labels T26.Labels.Routing T26.Assembly T26.Assembly.Production Thomson26

open Classical in
/-- All triangulations of the search that a label table excludes. -/
def lists : Lists :=
  ⟨classes.flatten.filter fun s => Deletes edge1 s, classes.flatten.filter fun s => Deletes nearA s⟩

open Classical in
theorem good : Good lists where
  edge s h := by
    have := (List.mem_filter.mp h).2
    exact @of_decide_eq_true _ _ this
  near s h := by
    have := (List.mem_filter.mp h).2
    exact @of_decide_eq_true _ _ this

open Classical in
theorem terminal {p : Plan} (one : ∀ s ∈ singles, s ∈ p.ends) (tree : ∀ s ∈ branches, s ∈ p.ends)
    {l : List Nat} (hl : l ∈ classes) {s : Nat} (hs : s ∈ l) : s ∈ (attach p lists).terminals := by
  have all : s ∈ classes.flatten := List.mem_flatten.mpr ⟨l,hl,hs⟩
  rcases fates l hl s hs with h | h | h | h
  · exact .inr (.inl (List.mem_filter.mpr ⟨all,decide_eq_true h⟩))
  · exact .inr (.inr (List.mem_filter.mpr ⟨all,decide_eq_true h⟩))
  · exact .inl (one s h)
  · exact .inl (tree s h)

/-- The plan of the final theorem: the end points are the triangulations of `roster8`. -/
def plan : Plan := attach (endPlan8 ⟨∅,∅,∅,∅,∅⟩) lists

theorem emit {Y : Config} {A : Faceted Y} (one : ∀ s ∈ singles, s ∈ T26.NetPaid.roster8.map Prod.fst)
    (tree : ∀ s ∈ branches, s ∈ T26.NetPaid.roster8.map Prod.fst) {l : List Nat} (hl : l ∈ classes)
    (found : ∃ (code : ℕ) (σ : Numbering), code ∈ l ∧ Realizes A σ code) : Hit8 A plan :=
  emit8 (fun _ h => terminal (p := endPlan8 ⟨∅,∅,∅,∅,∅⟩) one tree hl h) found

/-- In the form of the receipts of a class: every triangulation of its list is a terminal of `plan`. -/
theorem inside (one : ∀ s ∈ singles, s ∈ T26.NetPaid.roster8.map Prod.fst)
    (tree : ∀ s ∈ branches, s ∈ T26.NetPaid.roster8.map Prod.fst) {l : List Nat} (hl : l ∈ classes) :
    ∀ s ∈ l, s ∈ plan.terminals :=
  fun _ h => terminal (p := endPlan8 ⟨∅,∅,∅,∅,∅⟩) one tree hl h

end Maps26
end
end
