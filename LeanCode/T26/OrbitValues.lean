module
public import T26.Signed26.OrbitJoin
public import T26.Conclusion

/-!
# The energy of the reference configuration

`minimum_ceiling`: the energy of a minimizer is below the bound that all later estimates use.
The reference configuration itself is treated in the modules `Signed26`.
-/

@[expose] public section
namespace T26.Orbit
open Thomson26

theorem ceiling {d : Parameters} (hd : IsReference d) : E (X d) < 265.133326318 :=
  (Signed26.Orbit.energy_bounds hd).2.trans_lt (by norm_num)

theorem minimum_ceiling {Y : Config} (hy : minimizes Y) : energy Y < 265.133326318 := by
  obtain ⟨d,hd,_⟩ := Signed26.Orbit.exists_unique_reference
  apply (hy.2 _ ((admissible_iff _).mpr hd.2.1)).trans_lt
  rw [← E_eq]
  exact ceiling hd
end T26.Orbit

theorem T26.thomson_26_of_classification
    (classify : ∀ d, Thomson26.IsReference d → ∀ Y, T26.minimizes Y → T26.stationary Y →
      T26.Congruent Y (Thomson26.X d)) : Thomson26.Statement :=
  T26.thomson_26_points ⟨Signed26.Orbit.exists_unique_reference,classify⟩
