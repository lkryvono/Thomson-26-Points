module
public import T26.Certificates.N26.XP0
public import T26.Certificates.N26.XP4
public import T26.Certificates.N26.XP8
public import T26.Certificates.N26.XP12
public import T26.Certificates.N26.XP16
public import T26.Certificates.N26.XP20
public import T26.Certificates.N26.XP24
public import T26.Certificates.N26.XC0
public import T26.Certificates.N26.XC17
public import T26.Certificates.N26.XC33
public import T26.Certificates.N26.XC47
public import T26.Certificates.N26.XC62
public import T26.Certificates.N26.XC79
public import T26.Certificates.N26.XC95
public import T26.Certificates.N26.XC111
public import T26.Certificates.N26.XC126
public import T26.Certificates.N26.XC141
public import T26.Certificates.N26.XC155
public import T26.N26.XPsd
public import T26.N26.XGeo
public import T26.Net.Join
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace N26.X
open Net
theorem mix : ∀ i < Z.K.n, Z.K.rowOk i = true := by
  intro i hi
  change i < 26 at hi
  interval_cases i
  · exact m0
  · exact m1
  · exact m2
  · exact m3
  · exact m4
  · exact m5
  · exact m6
  · exact m7
  · exact m8
  · exact m9
  · exact m10
  · exact m11
  · exact m12
  · exact m13
  · exact m14
  · exact m15
  · exact m16
  · exact m17
  · exact m18
  · exact m19
  · exact m20
  · exact m21
  · exact m22
  · exact m23
  · exact m24
  · exact m25
theorem one : ∀ i < Z.K.n, Z.K.oneOk i = true := by
  intro i hi
  change i < 26 at hi
  interval_cases i
  · exact o0
  · exact o1
  · exact o2
  · exact o3
  · exact o4
  · exact o5
  · exact o6
  · exact o7
  · exact o8
  · exact o9
  · exact o10
  · exact o11
  · exact o12
  · exact o13
  · exact o14
  · exact o15
  · exact o16
  · exact o17
  · exact o18
  · exact o19
  · exact o20
  · exact o21
  · exact o22
  · exact o23
  · exact o24
  · exact o25
theorem cls : ∀ k < Z.nc, Z.classOk k = true := allB_app (allB_app (allB_app (allB_app (allB_app (allB_app (allB_app (allB_app (allB_app (allB_app (allB_app (fun k hk => absurd hk (Nat.not_lt_zero k)) c0) c17) c33) c47) c62) c79) c95) c111) c126) c141) c155
/-- All checks of the certificate. -/
theorem checks : Z.Checks xc 3 := ⟨size, mix, one, lin, fin, allB_iff mul, psd, allB_iff chord, cls, allB_iff fns, Or.inl ⟨rfl, rfl⟩⟩
end N26.X
