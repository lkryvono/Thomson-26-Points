module
public import T26.LongStep
public import T26.TwoStripSound
public import T26.Separation26
public import T26.SpreadPlane
public import T26.PlaneL0
public import T26.PlaneL1
public import T26.PlaneL2
public import T26.PlaneL3
public import T26.PlaneL4
public import T26.PlaneL5
public import T26.PlaneL6
public import T26.PlaneL7
public import T26.PlaneL8
public import T26.PlaneL9
public import T26.PlaneL10
public import T26.PlaneL11
public import T26.PlaneL12

@[expose] public section

namespace T26.Two
open scoped RealInnerProductSpace
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def planeL : Series := ⟨planeLS, planeLP, planeLW⟩
theorem planeLGood : planeL.OK := by
  constructor <;> decide +kernel

theorem planeLMinorant {Y : Config} (hy : admissible Y) (sep : Separated Y)
    (i j : Label) (ij : i ≠ j) : hs 17 planeL.p ⟪Y i, Y j⟫ ≤ ‖Y i - Y j‖⁻¹ := by
  have t := sep i j ij
  rw [chord] at t
  change hs 17 (coefs planeLS planeLP) _ ≤ _
  rw [hs_serD _ _ 17 rfl,inner_eq_chord hy.2]
  refine (resid_sound (X := 1113877103911668754551067286547922686741510866027480451801560673315252726369306002564920119950530126899082595110740822097336109551117050292542153642510306198303709637294986560078826707091456) (H := 556938551955834377275533643273961343370755433013740225900780336657626363184653001282460059975265063449541297555370411048668054775558525146271076821255153099151854818647493280039413353545728) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by norm_num) planeLres (chord_pos hy ij) ?_ ?_).le
  · push_cast; linarith
  · simp only [last]; push_cast; linarith [chord_le hy.2 i j]

theorem nL0Good : NodeOK nL0 := by
  apply NodeOK.stripped (ss := [nL0r0, nL0r1])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL0r0ok, by decide +kernel, nL0r1ok, by decide +kernel⟩

theorem nL1Good : NodeOK nL1 := by
  apply NodeOK.stripped (ss := [nL1r0, nL1r1, nL1r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL1r0ok, by decide +kernel, nL1r1ok, by decide +kernel, nL1r2ok, by decide +kernel⟩
theorem nL1step : longStepOK nL1 nL0 (1144/1000) (487/1000000) (158065538282/2^60)
    (1944) 32768 65007 (2367) 32768 65007 = true := by decide +kernel

theorem nL2Good : NodeOK nL2 := by
  apply NodeOK.stripped (ss := [nL2r0, nL2r1, nL2r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL2r0ok, by decide +kernel, nL2r1ok, by decide +kernel, nL2r2ok, by decide +kernel⟩
theorem nL2step : longStepOK nL2 nL1 (1144/1000) (483/1000000) (155413818822/2^60)
    (1711) 32768 65052 (1944) 32768 65007 = true := by decide +kernel

theorem nL3Good : NodeOK nL3 := by
  apply NodeOK.stripped (ss := [nL3r0, nL3r1, nL3r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL3r0ok, by decide +kernel, nL3r1ok, by decide +kernel, nL3r2ok, by decide +kernel⟩
theorem nL3step : longStepOK nL3 nL2 (1144/1000) (480/1000000) (153453852264/2^60)
    (1455) 32768 65096 (1711) 32768 65052 = true := by decide +kernel

theorem nL4Good : NodeOK nL4 := by
  apply NodeOK.stripped (ss := [nL4r0, nL4r1, nL4r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL4r0ok, by decide +kernel, nL4r1ok, by decide +kernel, nL4r2ok, by decide +kernel⟩
theorem nL4step : longStepOK nL4 nL3 (1144/1000) (476/1000000) (150917424954/2^60)
    (1287) 32768 65141 (1455) 32768 65096 = true := by decide +kernel

theorem nL5Good : NodeOK nL5 := by
  apply NodeOK.stripped (ss := [nL5r0, nL5r1, nL5r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL5r0ok, by decide +kernel, nL5r1ok, by decide +kernel, nL5r2ok, by decide +kernel⟩
theorem nL5step : longStepOK nL5 nL4 (1144/1000) (468/1000000) (149072750546/2^60)
    (1154) 32768 65185 (1287) 32768 65141 = true := by decide +kernel

theorem nL6Good : NodeOK nL6 := by
  apply NodeOK.stripped (ss := [nL6r0, nL6r1, nL6r2, nL6r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL6r0ok, by decide +kernel, nL6r1ok, by decide +kernel, nL6r2ok, by decide +kernel, nL6r3ok, by decide +kernel⟩
theorem nL6step : longStepOK nL6 nL5 (1144/1000) (473/1000000) (149072750546/2^60)
    (1023) 32768 65228 (1154) 32768 65185 = true := by decide +kernel

theorem nL7Good : NodeOK nL7 := by
  apply NodeOK.stripped (ss := [nL7r0, nL7r1, nL7r2, nL7r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL7r0ok, by decide +kernel, nL7r1ok, by decide +kernel, nL7r2ok, by decide +kernel, nL7r3ok, by decide +kernel⟩
theorem nL7step : longStepOK nL7 nL6 (1144/1000) (465/1000000) (149072750546/2^60)
    (947) 32768 65272 (1023) 32768 65228 = true := by decide +kernel

theorem nL8Good : NodeOK nL8 := by
  apply NodeOK.stripped (ss := [nL8r0, nL8r1, nL8r2, nL8r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL8r0ok, by decide +kernel, nL8r1ok, by decide +kernel, nL8r2ok, by decide +kernel, nL8r3ok, by decide +kernel⟩
theorem nL8step : longStepOK nL8 nL7 (1144/1000) (479/1000000) (152877391511/2^60)
    (898) 32768 65315 (947) 32768 65272 = true := by decide +kernel

theorem nL9Good : NodeOK nL9 := by
  apply NodeOK.stripped (ss := [nL9r0, nL9r1, nL9r2, nL9r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL9r0ok, by decide +kernel, nL9r1ok, by decide +kernel, nL9r2ok, by decide +kernel, nL9r3ok, by decide +kernel⟩
theorem nL9step : longStepOK nL9 nL8 (1144/1000) (460/1000000) (152877391511/2^60)
    (994) 32768 65360 (898) 32768 65315 = true := by decide +kernel

theorem nL10Good : NodeOK nL10 := by
  apply NodeOK.stripped (ss := [nL10r0, nL10r1, nL10r2, nL10r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL10r0ok, by decide +kernel, nL10r1ok, by decide +kernel, nL10r2ok, by decide +kernel, nL10r3ok, by decide +kernel⟩
theorem nL10step : longStepOK nL10 nL9 (1144/1000) (481/1000000) (154145605166/2^60)
    (919) 32768 65403 (994) 32768 65360 = true := by decide +kernel

theorem nL11Good : NodeOK nL11 := by
  apply NodeOK.stripped (ss := [nL11r0, nL11r1, nL11r2, nL11r3])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL11r0ok, by decide +kernel, nL11r1ok, by decide +kernel, nL11r2ok, by decide +kernel, nL11r3ok, by decide +kernel⟩
theorem nL11step : longStepOK nL11 nL10 (1144/1000) (470/1000000) (154145605166/2^60)
    (1045) 32768 65448 (919) 32768 65403 = true := by decide +kernel

theorem nL12Good : NodeOK nL12 := by
  apply NodeOK.stripped (ss := [nL12r0, nL12r1, nL12r2])
  simp only [stripOK,strips,Bool.and_eq_true]
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, nL12r0ok, by decide +kernel, nL12r1ok, by decide +kernel, nL12r2ok, by decide +kernel⟩
theorem nL12step : longStepOK nL12 nL11 (1144/1000) (487/1000000) (158065538282/2^60)
    (1707) 32768 65492 (1045) 32768 65448 = true := by decide +kernel

theorem planeLExclude {Y : Config} (hy : minimizes Y) (hu : energy Y ≤ U)
    {n : V} (hn : ‖n‖ = 1) {H : ℝ} (top : ∀ i, ⟪n,Y i⟫ ≤ H)
    (a : Fin 2 → Label) (inj : Function.Injective a) (onA : ∀ j, ⟪n,Y (a j)⟫ = H)
    (side : ∀ j, 1144/1000 ≤ ‖Y (a j) - Y (a (j+1))‖)
    (lo : ((50160 : ℝ) / 61396) ≤ H) (hi : H ≤ ((230755 : ℝ) / 281317)) : False := by
  have sp := separation26 hy hu
  have sep : ∀ i j, i ≠ j → 569/1000 ≤ ‖Y i - Y j‖ := by
    intro i j ij
    have := sp i j ij
    rw [chord] at this
    linarith
  have side' : ∀ j, ((1144/1000 : ℚ) : ℝ) ≤ ‖Y (a j) - Y (a (j+1))‖ := by
    push_cast; exact side
  rcases le_total H ((910275 : ℝ) / 1113797) with hi1 | lo1
  · refine longStep hy hu sep hn a inj top onA side' nL1Good nL0Good planeLGood (planeLMinorant hy.1 sp)
      nL1side nL0side nL1step lo hi1

  rcases le_total H ((45885 : ℝ) / 56125) with hi2 | lo2
  · refine longStep hy hu sep hn a inj top onA side' nL2Good nL1Good planeLGood (planeLMinorant hy.1 sp)
      nL2side nL1side nL2step lo1 hi2

  rcases le_total H ((102795 : ℝ) / 125693) with hi3 | lo3
  · refine longStep hy hu sep hn a inj top onA side' nL3Good nL2Good planeLGood (planeLMinorant hy.1 sp)
      nL3side nL2side nL3step lo2 hi3

  rcases le_total H ((116580 : ℝ) / 142501) with hi4 | lo4
  · refine longStep hy hu sep hn a inj top onA side' nL4Good nL3Good planeLGood (planeLMinorant hy.1 sp)
      nL4side nL3side nL4step lo3 hi4

  rcases le_total H ((147641 : ℝ) / 180409) with hi5 | lo5
  · refine longStep hy hu sep hn a inj top onA side' nL5Good nL4Good planeLGood (planeLMinorant hy.1 sp)
      nL5side nL4side nL5step lo4 hi5

  rcases le_total H ((40950 : ℝ) / 50022) with hi6 | lo6
  · refine longStep hy hu sep hn a inj top onA side' nL6Good nL5Good planeLGood (planeLMinorant hy.1 sp)
      nL6side nL5side nL6step lo5 hi6

  rcases le_total H ((76422 : ℝ) / 93322) with hi7 | lo7
  · refine longStep hy hu sep hn a inj top onA side' nL7Good nL6Good planeLGood (planeLMinorant hy.1 sp)
      nL7side nL6side nL7step lo6 hi7

  rcases le_total H ((74226 : ℝ) / 90610) with hi8 | lo8
  · refine longStep hy hu sep hn a inj top onA side' nL8Good nL7Good planeLGood (planeLMinorant hy.1 sp)
      nL8side nL7side nL8step lo7 hi8

  rcases le_total H ((67133 : ℝ) / 81925) with hi9 | lo9
  · refine longStep hy hu sep hn a inj top onA side' nL9Good nL8Good planeLGood (planeLMinorant hy.1 sp)
      nL9side nL8side nL9step lo8 hi9

  rcases le_total H ((83809 : ℝ) / 102241) with hi10 | lo10
  · refine longStep hy hu sep hn a inj top onA side' nL10Good nL9Good planeLGood (planeLMinorant hy.1 sp)
      nL10side nL9side nL10step lo9 hi10

  rcases le_total H ((149265 : ℝ) / 182033) with hi11 | lo11
  · refine longStep hy hu sep hn a inj top onA side' nL11Good nL10Good planeLGood (planeLMinorant hy.1 sp)
      nL11side nL10side nL11step lo10 hi11

  refine longStep hy hu sep hn a inj top onA side' nL12Good nL11Good planeLGood (planeLMinorant hy.1 sp)
    nL12side nL11side nL12step lo11 hi

end T26.Two
