module
public import T26.SepStep
public import T26.SepBase
public import T26.Crossing
public import T26.Sep520
public import T26.Sep548
public import T26.Sep561
public import T26.Sep566
public import T26.Sep568
public import T26.Sep569

@[expose] public section

namespace T26.Two
set_option maxHeartbeats 1500000
theorem separation26 {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U) : Separated Y := by
  have g455 : Beyond Y 455 := by
    intro i j ij
    have h : 0.455 < ‖Y i - Y j‖ := lt_of_not_ge fun le => (not_lt.mpr hu) (short_energy hy.1 ij le)
    push_cast; linarith
  have g520 : Beyond Y 520 := by
    refine sepStep hy hu g455 (G := s520grid) s520_res s520_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s520_m0
    · exact s520_m1
    · exact s520_m2
    · exact s520_m3
    · exact s520_m4
  have g548 : Beyond Y 548 := by
    refine sepStep hy hu g520 (G := s548grid) s548_res s548_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s548_m0
    · exact s548_m1
    · exact s548_m2
    · exact s548_m3
    · exact s548_m4
  have g561 : Beyond Y 561 := by
    refine sepStep hy hu g548 (G := s561grid) s561_res s561_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s561_m0
    · exact s561_m1
    · exact s561_m2
    · exact s561_m3
    · exact s561_m4
  have g566 : Beyond Y 566 := by
    refine sepStep hy hu g561 (G := s566grid) s566_res s566_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s566_m0
    · exact s566_m1
    · exact s566_m2
    · exact s566_m3
    · exact s566_m4
  have g568 : Beyond Y 568 := by
    refine sepStep hy hu g566 (G := s568grid) s568_res s568_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s568_m0
    · exact s568_m1
    · exact s568_m2
    · exact s568_m3
    · exact s568_m4
  have g569 : Beyond Y 569 := by
    refine sepStep hy hu g568 (G := s569grid) s569_res s569_sc ?_ (by decide +kernel)
    intro m hm
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl
    · exact s569_m0
    · exact s569_m1
    · exact s569_m2
    · exact s569_m3
    · exact s569_m4
  intro i j ij
  have h := g569 i j ij
  push_cast at h
  unfold chord
  linarith
end T26.Two

-- The local theorem audit includes private lemmas.
