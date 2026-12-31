module
public import T26.ReadPrice
public import T26.Guide13
@[expose] public section
noncomputable section
namespace G16.Production
open T26 T26.Words TraceUse T26.CaseGeometry T26.Face T26.Assembly T26.Rims
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000

structure Shelf where
  K : ℕ
  targets : List Toll.Target
def Shelf.Valid (m : Shelf) (d : Stock) := Toll.Target.Pass d.a m.K m.targets

/-- Fixed indices for a radial box. None of the eight indices depend on
the unpublished packed intermediates used to certify a page. -/
structure Keys where
  first : Axes.Tag
  next : Axes.Tag
  last : Axes.Tag
  slots : Bool → Bool → Bool → Place
def Keys.trace (x : Keys) (d : Stock) (w : ℕ → Pane.Inputs) : Axes.Trace :=
  ⟨x.first,x.next,x.last,fun a f g => (x.slots a f g).read d w⟩
def blank : ℕ → Pane.Inputs := fun _ _ => 0
def ReadsAt (m : Shelf) (b : Radials) (d : Stock) (s : Sector) (z J i j : ℕ) :=
  ∃ x : Keys, ∃ t ∈ m.targets, t.J = J ∧ i<m.K ∧ j<m.K ∧
     (x.trace d blank).Selection b.T b.L s z ∧ Aligned b (x.trace d blank) ∧
     ∀ a f g, Address (x.slots a f g) d m.K i j t

variable {b : Radials} {d : Stock} {m : Shelf} {s : Sector} {z J i j : ℕ}
theorem fixed (p : m.Valid d) (r : ReadsAt m b d s z J i j) (w : ℕ → Pane.Inputs) :
    Selected b d w s z (mat J i j) := by
  obtain ⟨x,t,h,rfl,u,v,a,k,loc⟩ := r
  apply read_matrix (tr:=x.trace d w) p h u v
  · exact ⟨a.price,a.first,a.next,a.last,a.x,a.y,a.w⟩
  · intro l n g
    have h := k l n g
    exact ⟨h.wage,h.centre,h.next,h.last⟩
  · exact fun l n g => ⟨_,loc l n g,rfl⟩

end G16.Production
end
