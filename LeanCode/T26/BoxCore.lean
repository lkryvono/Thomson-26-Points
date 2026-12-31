module
public import T26.R6.Dag
public import T26.PairMask
public import T26.R6.Pair26
public import T26.R5.Packed

/-!
# One box of edge lengths

`Pay8 z` is the statement about the box `z`: if the hull of a minimizer is the triangulation of `z` and its
edge lengths lie in the box, then the minimizer is congruent to the configuration of the theorem. `pay8`
proves it from the checks of the box.
-/

@[expose] public section
namespace T26.Assembly.Production
open CaseGeometry Thomson26
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section

/-- The box module may hide its inputs and expose only a single stamp. -/
def Pay8 (z : Cert.Stamp) : Prop :=
  ∀ {d : Parameters}, IsReference d → ∀ {Y : Config} (A : Faceted Y)
   {ρ : Equiv.Perm Label} (B : Faceted (Y ∘ ρ)), minimizes (Y ∘ ρ) → Ready26 B →
   One.Relabel A ρ B → One.IsRoot A ρ z.e → Cert.Net.Inside z.b (One.lengths z.e Y ρ) →
   T26.Congruent (Y ∘ ρ) (X d)

theorem plain8 {z : Cert.Stamp}
    (h : ∀ {Y : Config} {A : Faceted Y} {ρ : Equiv.Perm Label} {B : Faceted (Y ∘ ρ)},
      Ready26 B → One.Relabel A ρ B → One.IsRoot A ρ z.e →
      Cert.Net.Inside z.b (One.lengths z.e Y ρ) → One.PairTest B →
      265.133326318 < energy (Y ∘ ρ)) : Pay8 z := by
  intro d hd Y A ρ B hy g rel a b
  have st := stationary_of_minimizes hy
  have c := Orbit.minimum_ceiling hy
  have pt := T26.common_for_classify B hy (T26.p3 _ hy st c) g
  exact False.elim ((h g rel a b pt).not_ge c.le)

def Lower8 (D : Cert.Data) :=
  ∀ {Y : Config} {A : Faceted Y}, Ready26 A → One.HasCode A D → One.PairTest A → One.Box Y D →
     265.133326318 - ((D.mu:ℝ) / One.scale * (D.T / One.scale - Ball.Cert.Packed.dist D.C Y)) < energy Y

end
end T26.Assembly.Production
