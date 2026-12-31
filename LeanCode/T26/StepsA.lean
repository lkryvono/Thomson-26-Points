module
public import T26.TwoStep
public import T26.TwoStripSound
public import T26.Separation26
public import T26.SpreadPlane
public import T26.PlaneA0
public import T26.PlaneA1
public import T26.PlaneA2
public import T26.PlaneA3
public import T26.PlaneA4
public import T26.PlaneA5
public import T26.PlaneA6
public import T26.PlaneA7
public import T26.PlaneA8
public import T26.PlaneA9
public import T26.PlaneA10
public import T26.PlaneA11
public import T26.PlaneA12

@[expose] public section

namespace T26.Two
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def planeA : Series := ⟨planeAS, planeAP, planeAW⟩
theorem planeAGood : planeA.OK := by
  constructor <;> decide +kernel

theorem planeAMinorant {Y : Config} (hy : admissible Y) (sep : Separated Y)
    (i j : Label) (ij : i ≠ j) : hs 17 planeA.p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹ := by
  have t := sep i j ij
  rw [chord] at t
  change hs 17 (coefs planeAS planeAP) _ ≤ _
  rw [hs_serD _ _ 17 rfl,inner_eq_chord hy.2]
  refine (resid_sound (X := 1113877103911668754551067286547922686741510866027480451801560673315252726369306002564920119950530126899082595110740822097336109551117050292542153642510306198303709637294986560078826707091456) (H := 556938551955834377275533643273961343370755433013740225900780336657626363184653001282460059975265063449541297555370411048668054775558525146271076821255153099151854818647493280039413353545728) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) planeAres (chord_pos hy ij) ?_ ?_).le
  · push_cast; linarith
  · simp only [last]; push_cast; linarith [chord_le hy.2 i j]

theorem nA0Good : NodeOK nA0 := by
  apply NodeOK.stripped (ss := [nA0r0, nA0r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA0r0ok, by decide +kernel, nA0r1ok, by decide +kernel⟩

theorem nA1Good : NodeOK nA1 := by
  apply NodeOK.stripped (ss := [nA1r0, nA1r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA1r0ok, by decide +kernel, nA1r1ok, by decide +kernel⟩
theorem nA1step : stepOK nA1 nA0 (930/1000) (3876/1000000) (8539343708172/2^60)
    (5469) 32768 52847 (6423) 32768 52847 = true := by decide +kernel

theorem nA2Good : NodeOK nA2 := by
  apply NodeOK.stripped (ss := [nA2r0, nA2r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA2r0ok, by decide +kernel, nA2r1ok, by decide +kernel⟩
theorem nA2step : stepOK nA2 nA1 (930/1000) (3886/1000000) (8588919332870/2^60)
    (4741) 32768 53139 (5469) 32768 52847 = true := by decide +kernel

theorem nA3Good : NodeOK nA3 := by
  apply NodeOK.stripped (ss := [nA3r0, nA3r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA3r0ok, by decide +kernel, nA3r1ok, by decide +kernel⟩
theorem nA3step : stepOK nA3 nA2 (930/1000) (3910/1000000) (8692912852586/2^60)
    (4040) 32768 53436 (4741) 32768 53139 = true := by decide +kernel

theorem nA4Good : NodeOK nA4 := by
  apply NodeOK.stripped (ss := [nA4r0, nA4r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA4r0ok, by decide +kernel, nA4r1ok, by decide +kernel⟩
theorem nA4step : stepOK nA4 nA3 (930/1000) (3931/1000000) (8788490045318/2^60)
    (3735) 32768 53739 (4040) 32768 53436 = true := by decide +kernel

theorem nA5Good : NodeOK nA5 := by
  apply NodeOK.stripped (ss := [nA5r0, nA5r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA5r0ok, by decide +kernel, nA5r1ok, by decide +kernel⟩
theorem nA5step : stepOK nA5 nA4 (930/1000) (3946/1000000) (8857088874842/2^60)
    (3625) 32768 54048 (3735) 32768 53739 = true := by decide +kernel

theorem nA6Good : NodeOK nA6 := by
  apply NodeOK.stripped (ss := [nA6r0, nA6r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA6r0ok, by decide +kernel, nA6r1ok, by decide +kernel⟩
theorem nA6step : stepOK nA6 nA5 (930/1000) (3957/1000000) (8907586836743/2^60)
    (3671) 32768 54362 (3625) 32768 54048 = true := by decide +kernel

theorem nA7Good : NodeOK nA7 := by
  apply NodeOK.stripped (ss := [nA7r0, nA7r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA7r0ok, by decide +kernel, nA7r1ok, by decide +kernel⟩
theorem nA7step : stepOK nA7 nA6 (930/1000) (4007/1000000) (9138862890568/2^60)
    (3904) 32768 54682 (3671) 32768 54362 = true := by decide +kernel

theorem nA8Good : NodeOK nA8 := by
  apply NodeOK.stripped (ss := [nA8r0, nA8r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA8r0ok, by decide +kernel, nA8r1ok, by decide +kernel⟩
theorem nA8step : stepOK nA8 nA7 (930/1000) (3994/1000000) (9138862890568/2^60)
    (4434) 32768 55011 (3904) 32768 54682 = true := by decide +kernel

theorem nA9Good : NodeOK nA9 := by
  apply NodeOK.stripped (ss := [nA9r0, nA9r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA9r0ok, by decide +kernel, nA9r1ok, by decide +kernel⟩
theorem nA9step : stepOK nA9 nA8 (930/1000) (4044/1000000) (9312031700560/2^60)
    (4827) 32768 55344 (4434) 32768 55011 = true := by decide +kernel

theorem nA10Good : NodeOK nA10 := by
  apply NodeOK.stripped (ss := [nA10r0, nA10r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA10r0ok, by decide +kernel, nA10r1ok, by decide +kernel⟩
theorem nA10step : stepOK nA10 nA9 (930/1000) (4084/1000000) (9502724917422/2^60)
    (5424) 32768 55686 (4827) 32768 55344 = true := by decide +kernel

theorem nA11Good : NodeOK nA11 := by
  apply NodeOK.stripped (ss := [nA11r0, nA11r1, nA11r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA11r0ok, by decide +kernel, nA11r1ok, by decide +kernel, nA11r2ok, by decide +kernel⟩
theorem nA11step : stepOK nA11 nA10 (930/1000) (4099/1000000) (9574090758557/2^60)
    (6177) 32768 56036 (5424) 32768 55686 = true := by decide +kernel

theorem nA12Good : NodeOK nA12 := by
  apply NodeOK.stripped (ss := [nA12r0, nA12r1, nA12r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nA12r0ok, by decide +kernel, nA12r1ok, by decide +kernel, nA12r2ok, by decide +kernel⟩
theorem nA12step : stepOK nA12 nA11 (930/1000) (4115/1000000) (9650644746463/2^60)
    (7238) 32768 56393 (6177) 32768 56036 = true := by decide +kernel

theorem planeAExclude {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U)
    {n : V} (hn : ‖n‖ = 1) {H : ℝ} (top : ∀ i, ⟪n,Y i⟫ ≤ H)
    (a : Fin 3 → Label) (inj : Function.Injective a) (onA : ∀ j, ⟪n,Y (a j)⟫ = H)
    (side : ∀ j, 930/1000 ≤ ‖Y (a j) - Y (a (j+1))‖)
    (lo : ((50160 : ℝ) / 61396) ≤ H) (hi : H ≤ ((74336 : ℝ) / 88114)) : False := by
  have sp := separation26 hy hu
  have sep : ∀ i j, i ≠ j → 569/1000 ≤ ‖Y i - Y j‖ := by
    intro i j ij
    have := sp i j ij
    rw [chord] at this
    linarith
  have side' : ∀ j, ((930/1000 : ℚ) : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖ := by
    push_cast; exact side
  rcases le_total H ((197944 : ℝ) / 241625) with hi1 | lo1
  · refine step hy hu sep hn a inj top onA side' nA1Good nA0Good planeAGood (planeAMinorant hy.1 sp)
      nA1side nA0side ?_ nA1step lo hi1
    intro X eq
    norm_num
  rcases le_total H ((88365 : ℝ) / 107573) with hi2 | lo2
  · refine step hy hu sep hn a inj top onA side' nA2Good nA1Good planeAGood (planeAMinorant hy.1 sp)
      nA2side nA1side ?_ nA2step lo1 hi2
    intro X eq
    norm_num
  rcases le_total H ((72345 : ℝ) / 87833) with hi3 | lo3
  · refine step hy hu sep hn a inj top onA side' nA3Good nA2Good planeAGood (planeAMinorant hy.1 sp)
      nA3side nA2side ?_ nA3step lo2 hi3
    intro X eq
    norm_num
  rcases le_total H ((176688 : ℝ) / 213937) with hi4 | lo4
  · refine step hy hu sep hn a inj top onA side' nA4Good nA3Good planeAGood (planeAMinorant hy.1 sp)
      nA4side nA3side ?_ nA4step lo3 hi4
    intro X eq
    norm_num
  rcases le_total H ((237495 : ℝ) / 286793) with hi5 | lo5
  · refine step hy hu sep hn a inj top onA side' nA5Good nA4Good planeAGood (planeAMinorant hy.1 sp)
      nA5side nA4side ?_ nA5step lo4 hi5
    intro X eq
    norm_num
  rcases le_total H ((101821 : ℝ) / 122629) with hi6 | lo6
  · refine step hy hu sep hn a inj top onA side' nA6Good nA5Good planeAGood (planeAMinorant hy.1 sp)
      nA6side nA5side ?_ nA6step lo5 hi6
    intro X eq
    norm_num
  rcases le_total H ((389821 : ℝ) / 468229) with hi7 | lo7
  · refine step hy hu sep hn a inj top onA side' nA7Good nA6Good planeAGood (planeAMinorant hy.1 sp)
      nA7side nA6side ?_ nA7step lo6 hi7
    intro X eq
    norm_num
  rcases le_total H ((725625 : ℝ) / 869273) with hi8 | lo8
  · refine step hy hu sep hn a inj top onA side' nA8Good nA7Good planeAGood (planeAMinorant hy.1 sp)
      nA8side nA7side ?_ nA8step lo7 hi8
    intro X eq
    norm_num
  rcases le_total H ((300235 : ℝ) / 358717) with hi9 | lo9
  · refine step hy hu sep hn a inj top onA side' nA9Good nA8Good planeAGood (planeAMinorant hy.1 sp)
      nA9side nA8side ?_ nA9step lo8 hi9
    intro X eq
    norm_num
  rcases le_total H ((216433 : ℝ) / 257905) with hi10 | lo10
  · refine step hy hu sep hn a inj top onA side' nA10Good nA9Good planeAGood (planeAMinorant hy.1 sp)
      nA10side nA9side ?_ nA10step lo9 hi10
    intro X eq
    norm_num
  rcases le_total H ((359273 : ℝ) / 426985) with hi11 | lo11
  · refine step hy hu sep hn a inj top onA side' nA11Good nA10Good planeAGood (planeAMinorant hy.1 sp)
      nA11side nA10side ?_ nA11step lo10 hi11
    intro X eq
    norm_num
  refine step hy hu sep hn a inj top onA side' nA12Good nA11Good planeAGood (planeAMinorant hy.1 sp)
    nA12side nA11side ?_ nA12step lo11 hi
  intro X eq
  norm_num
end T26.Two
