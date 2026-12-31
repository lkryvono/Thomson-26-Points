module
public import T26.Bounds
public import T26.NoThree26
public import T26.Test2

@[expose] public section

/-! All geometry fields discharged. The final ledger must still identify the
reference orbit on every surviving hull. -/
namespace T26
open Thomson26 CaseGeometry

theorem from_classify
    (classify : ∀ d, IsReference d → ∀ Y, minimizes Y → stationary Y →
      ∀ A : Faceted Y, Ready26 A → T26.Congruent Y (X d)) : Statement :=
  thomson_26_from_search {
    p3 := p3
    three := fun _ h _ b A => noThree26 h b A
    test2 := fun _ h _ _ A g => test2_26 h A g
    classify := classify
  }
end T26

-- The local theorem audit includes private lemmas.
