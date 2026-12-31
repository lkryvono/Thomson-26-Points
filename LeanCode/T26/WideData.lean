module
public import T26.WideRad
@[expose] public section
noncomputable section
namespace T26.Wide
open Two Zonal Finset
set_option maxHeartbeats 0
set_option maxRecDepth 20000
def scale : ℤ := 1000000000000
def plain : List ℤ := [849342730181, 567613783936, 337695505114, 175274396284, 77075983782, 27610225184, 7398975193, 1311300010, 200000, 200000, 200000, 109059695, 70567542, 67777885, 200000, 1765708, 200000, 200000, 200000, 200000, 24820625, 28514262, 32680571, 4357096]
theorem plain_floor {r : ℝ} (h : 0.931 < r) (u : r ≤ 2) :
    serD 0 plain (1-r^2/2) / scale < r⁻¹ := by
  apply resid_sound (X:=2^1712) (H:=2^1711) (n:=49) (d:=1000000) (c:=931000) (l:=[1198250, 1465500, 1732750, 1866375, 2000000])
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · linarith
  · push_cast; linarith
  · change _ ≤ ((2000000 : ℤ) : ℝ)
    push_cast;linarith
def mix : List ℤ := [847143784896, 561246746182, 327308216106, 162391223458, 63977446040, 17172542100, 1378860954, -910410804, 0, 0, 0, -180746350, -12361412, 70492228, 0, 2523279, 0, 0, 0, 0, 9510615, -14280775, -31702323, -334441]
theorem mix_floor {r : ℝ} (h : 0.931 < r) (u : r ≤ 2) :
    serD 0 mix (1-r^2/2) / scale < r⁻¹ := by
  apply resid_sound (X:=2^1712) (H:=2^1711) (n:=49) (d:=1000000) (c:=931000) (l:=[1064625, 1198250, 1465500, 1732750, 1866375, 2000000])
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
  · linarith
  · push_cast; linarith
  · change _ ≤ ((2000000 : ℤ) : ℝ)
    push_cast;linarith
def both : List ℤ := [0, 554951524307, 317240802365, 150455372492, 53105246503, 10680953741, 257168803, 632368940, 200000, 200000, 200000, 300035728, 2360711, 73606570, 200000, 4246993, 200000, 200000, 200000, 200000, 3819127, 7310067, 31124074, 200000]
theorem matrices : ∀ l : Fin 23, 0 < plain.getD (l.val+1) 0 ∧
    mix.getD (l.val+1) 0 ^ 2 ≤ plain.getD (l.val+1) 0 * both.getD (l.val+1) 0 := by decide +kernel
end T26.Wide
