module
public import T26.Z26Goals
public import T26.Z26LaneSupport
@[expose] public section
noncomputable section
namespace G16.Bridge
open T26 T26.Words T26.Face T26.CaseGeometry T26.Assembly T26.Rims T26.One.Lane
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 22000
structure Physical (s : Sector) : Prop where
  x : 0.569 < s.r ∧ s.r < 1.144
  y : 0.569 < s.u ∧ s.u < 1.144
  z : 0.569 < s.v ∧ s.v < 1.144
  short : s.r < 0.930 ∨ s.u < 0.930 ∨ s.v < 0.930
  height : 0 ≤ slack s.r s.u s.v
theorem slack_symm (x y z : ℝ) : slack x z y = slack x y z := by
  unfold slack gram Face.Δ
  ring
theorem Physical.perm {s : Sector} (g : Physical s) : Physical (swap s) :=
  ⟨g.x,g.z,g.y,g.short.imp_right Or.symm,(slack_symm s.r s.u s.v).symm ▸ g.height⟩
variable {Y : Config} {A : Faceted Y} {i j : T26.Label}
theorem at_face (act : Actual A) (P : Words.Plan) (e : A.Edge i j) :
    Physical (P.face A i j) := by
  have t := Rims.triangle_step act.ready e
  have tile := act.ready.geo.facial (triangle_in_faces A.mask_sym t)
  have f {a b : T26.Label} (u : A.Edge a b) :
      0.569 < chord Y a b ∧ chord Y a b < 1.144 :=
    ⟨act.ready.geo.sep _ _ u.ne,act.ready.geo.short _ _ u⟩
  have sh := act.ready.short _ _ _ tile
  exact ⟨f t.2.2.2.2.1,f t.2.2.2.2.2,f e,by
    rcases sh with a|b|c
    · exact .inr (.inr a)
    · exact .inl b
    · exact .inr (.inl c),
    (support_det (Labels.tile_domain act.ready.geo act.bounds tile)).1⟩
theorem physical (act : Actual A) (P : Words.Plan) (e : A.Edge i j) (r : Bool) :
    Physical (orient (P.face A i j) r) := by
  cases r
  · exact at_face act P e
  · exact (at_face act P e).perm
end G16.Bridge
end
