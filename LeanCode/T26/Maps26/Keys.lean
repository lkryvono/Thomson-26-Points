module
public import T26.Maps26.Join
public import T26.Certificates.BoxInventory.BoxInventory

/-!
# The lists `singles` and `branches` are the lists of the boxes

`keys`: a book of boxes whose triangulations are those of `T26.BoxInventory` contains all end points of the search.
-/

@[expose] public section
noncomputable section
namespace Maps26
open T26 T26.CaseGeometry T26.Labels T26.Assembly.Production Thomson26
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem singles_eq : singles = singleCodes := by decide +kernel
theorem branches_eq : branches = branchCodes := by decide +kernel

theorem keys {book : List ℕ} (h : book = singleCodes ++ branchCodes) :
    (∀ s ∈ singles, s ∈ book) ∧ ∀ s ∈ branches, s ∈ book := by
  rw [h,singles_eq,branches_eq]
  exact ⟨fun _ m => List.mem_append.mpr (.inl m),fun _ m => List.mem_append.mpr (.inr m)⟩

/-- `emit` with the list of the boxes: every triangulation of the search is a terminal of the plan. -/
theorem emit_keys (h : NetPaid.roster8.map Prod.fst = singleCodes ++ branchCodes)
    {Y : Config} {A : Faceted Y} {l : List Nat} (hl : l ∈ classes)
    (found : ∃ (code : ℕ) (σ : Numbering), code ∈ l ∧ Realizes A σ code) : Hit8 A plan :=
  emit (keys h).1 (keys h).2 hl found

end Maps26
end
end
