module
public import T26.Join26.End
public import T26.G2Collected
public import T26.Sectors260
public import T26.Sectors261
public import T26.TablesBC
public import T26.FoldClasses26

/-!
# The theorem for 26 points from its boxes

Everything except the boxes is filled in here: the price tables of the two banks (`supply0`, `supply1`), the 117
impossible classes and the 72 classes with at most one vertex of degree 8 (`Collected`), the 28 classes with two
(`X3.allFold`, `X3.allFoldL`), and the price tables of the triangulations (`X3.pages26`).

`thomson26_parts` has the three statements about the boxes as its only hypotheses.
-/

@[expose] public section
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
noncomputable section
namespace T26.Join26
open Assembly.Production Labels Labels.Routing T26.NetPaid

/-- The price tables of bank 0: every item of the record is proved in the modules of bank 0. -/
def supply0 : Metal260.Supply :=
  open Inventory260 Geo260 in
  ⟨book,master,ledger,stamp,Radials26P0.reg,fee0,fee1,evidence,sound,Radials26P0.paid,links⟩

/-- The price tables of bank 1: every item of the record is proved in the modules of bank 1. -/
def supply1 : Metal261.Supply :=
  open Inventory261 Geo261 in
  ⟨book,master,ledger,stamp,Radials26P1.reg,fee0,fee1,evidence,sound,Radials26P1.paid,links⟩

theorem both {a b : List ℕ} (f : ∀ i ∈ a, ∃ l ∈ Maps26.classes, i ∈ l) (g : ∀ i ∈ b, ∃ l ∈ Maps26.classes, i ∈ l) :
    ∀ i ∈ a ++ b, ∃ l ∈ Maps26.classes, i ∈ l :=
  fun i h => (List.mem_append.mp h).elim (f i) (g i)

/-- The triangulations that the search leaves are those of `Maps26`. -/
theorem within : ∀ i ∈ Collected.terminals, ∃ l ∈ Maps26.classes, i ∈ l :=
  (both (both (both (both (both (fun i h => ⟨_,Maps26.C0_0_0.mem,h⟩) (fun i h => ⟨_,Maps26.C1_0_0.mem,h⟩)) (both (fun i h => ⟨_,Maps26.C2_0_0.mem,h⟩) (fun i h => ⟨_,Maps26.C3_0_0.mem,h⟩))) (both (both (fun i h => ⟨_,Maps26.C4_0_0.mem,h⟩) (fun i h => ⟨_,Maps26.C0_1_0.mem,h⟩)) (both (fun i h => ⟨_,Maps26.C1_1_0.mem,h⟩) (fun i h => ⟨_,Maps26.C2_1_0.mem,h⟩)))) (both (both (both (fun i h => ⟨_,Maps26.C3_1_0.mem,h⟩) (fun i h => ⟨_,Maps26.C4_1_0.mem,h⟩)) (both (fun i h => ⟨_,Maps26.C0_2_0.mem,h⟩) (fun i h => ⟨_,Maps26.C1_2_0.mem,h⟩))) (both (both (fun i h => ⟨_,Maps26.C2_2_0.mem,h⟩) (fun i h => ⟨_,Maps26.C3_2_0.mem,h⟩)) (both (fun i h => ⟨_,Maps26.C4_2_0.mem,h⟩) (both (fun i h => ⟨_,Maps26.C0_3_0.mem,h⟩) (fun i h => ⟨_,Maps26.C1_3_0.mem,h⟩)))))) (both (both (both (both (fun i h => ⟨_,Maps26.C2_3_0.mem,h⟩) (fun i h => ⟨_,Maps26.C3_3_0.mem,h⟩)) (both (fun i h => ⟨_,Maps26.C4_3_0.mem,h⟩) (fun i h => ⟨_,Maps26.C0_4_0.mem,h⟩))) (both (both (fun i h => ⟨_,Maps26.C1_4_0.mem,h⟩) (fun i h => ⟨_,Maps26.C2_4_0.mem,h⟩)) (both (fun i h => ⟨_,Maps26.C3_4_0.mem,h⟩) (fun i h => ⟨_,Maps26.C4_4_0.mem,h⟩)))) (both (both (both (fun i h => ⟨_,Maps26.C5_4_0.mem,h⟩) (fun i h => ⟨_,Maps26.C0_0_1.mem,h⟩)) (both (fun i h => ⟨_,Maps26.C1_0_1.mem,h⟩) (fun i h => ⟨_,Maps26.C2_0_1.mem,h⟩))) (both (both (fun i h => ⟨_,Maps26.C3_0_1.mem,h⟩) (fun i h => ⟨_,Maps26.C0_1_1.mem,h⟩)) (both (fun i h => ⟨_,Maps26.C1_1_1.mem,h⟩) (both (fun i h => ⟨_,Maps26.C2_1_1.mem,h⟩) (fun i h => ⟨_,Maps26.C3_1_1.mem,h⟩)))))))

theorem certificates : X3.Certificates (part Collected.terminals) :=
  X3.assembled X3.pages26 (Collected.negative supply0 supply1)
    (Collected.searched supply0 supply1 Maps26.plan) X3.allFold X3.allFoldL

/-- The theorem for 26 points from the statements about its boxes: the roster names every triangulation of the two
lists of `Maps26`, and no box of the roster contains another minimizer. -/
theorem thomson26_parts
    (one : ∀ s ∈ Maps26.singles, s ∈ roster8.map Prod.fst)
    (tree : ∀ s ∈ Maps26.branches, s ∈ roster8.map Prod.fst)
    (paid : NetOK → Payments8) : Thomson26.Statement :=
  thomson26_of certificates within X3.pages26 one tree paid
end T26.Join26
end
