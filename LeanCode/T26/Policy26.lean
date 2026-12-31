module
public import T26.Market26
@[expose] public section
open Finset T26 T26.Assembly T26.Census T26.Search T26.CaseGeometry T26.Axes T26.Words T26.Face T26.Rims G16.Production
namespace X3
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {Y : Config} {A : Faceted Y}
theorem fixedPrice (t : Outer.Table) (r : Outer.Radius) (h : r.n=2300000000) :
    t.p = (t.c r).price := by
  have l : r.len = 0.23 := by norm_num [Outer.Radius.len,h,P16.S]
  rw [Outer.Table.c,l]
  rfl
/-- Each directed edge has two values. In the gross fee the transfer jet
is subtracted exactly once before cancellation over the hull. -/
structure Policy where
  alphabet : Bool
  W : Point → ℝ
  C : Fee
  D : Fee
  gross : Fee
  tr : Fee
namespace Policy
variable (π : Policy)
def plan : Words.Plan :=
  ⟨(rates π.alphabet).p,π.W,π.C,π.D,
    fun i j => (π.gross i j - π.gross j i)/2 - Fix.sc*((π.tr i j-π.tr j i)/2),
    fun i j => (π.tr i j-π.tr j i)/2,fun _ _ => 1000000,fun _ _ => 0⟩
theorem shares (i j k : Point) (_ : A.atlas.Tri j i k) :
    π.plan.a i j+π.plan.a j k+π.plan.a k i=3000000 := by norm_num [plan]
theorem rev (i j : Point) (_ : A.Edge i j) : π.plan.e i j = -π.plan.e j i := by
  unfold plan;dsimp;ring
theorem spoke (i j : Point) (_ : A.Edge i j) : π.plan.sp i j = -π.plan.sp j i := by
  simp [plan]
theorem balance (i j k : Point) :
    2*(π.plan.corner A i j k).debit = π.D j k + π.D k j + π.gross j k - π.gross k j := by
  simp only [Words.Plan.corner,Words.Plan.wire,plan]
  ring
theorem valid (A : Faceted Y) : π.plan.Valid A :=
  ⟨legal _,π.shares,π.rev,π.spoke⟩
def lane (c : X3.Stock) (p : Market.Plan) (_a : Actual A)
    (budget : p.check=true) (source : p.diff=raw π.alphabet)
    (patch : ¬p.plain=true → p.patch.check=true ∧ ∀ k, k<p.patch.K → p.counts k≤p.patch.cap k)
    (few : (eight A).card ≤ 1) (cols : ∀ i, color A i < p.patch.K)
    (counts : ∀ k, k<p.patch.K → p.counts k=n A k)
    (rows : ∀ i, Row c A π.plan p i) : Lane A :=
  ⟨c,π.plan,p,π.alphabet,rfl,π.shares,π.rev,π.spoke,budget,source,patch,few,cols,counts,rows⟩
end Policy
end
end X3
