module
public import T26.Certificates.Stock.Stock13
public import T26.Angles26P1
public import T26.Certificates.Band.Band26P1J0
public import T26.Certificates.Band.Band26P1J1
public import T26.Certificates.Band.Band26P1J2
public import T26.Certificates.Band.Band26P1J3
public import T26.Certificates.Band.Band26P1J4
public import T26.Certificates.Band.Band26P1J5
public import T26.Certificates.Band.Band26P1J6
public import T26.Certificates.Band.Band26P1J7
public import T26.Certificates.Band.Band26P1J8
public import T26.Certificates.Band.Band26P1J9
public import T26.Certificates.Band.Band26P1J10
public import T26.Certificates.Band.Band26P1J11
public import T26.Certificates.Band.Band26P1J12
public import T26.Certificates.Band.Band26P1J13
public import T26.Certificates.Band.Band26P1J14
public import T26.Certificates.Band.Band26P1J15
public import T26.Certificates.Band.Band26P1J16
public import T26.Certificates.Band.Band26P1J17
public import T26.Certificates.Band.Band26P1J18
public import T26.Certificates.Band.Band26P1J19
public import T26.Certificates.Band.Band26P1J20
public import T26.Certificates.Band.Band26P1J21
public import T26.Certificates.Band.Band26P1J22
public import T26.Certificates.Band.Band26P1J23
public import T26.Certificates.Band.Band26P1J24
public import T26.Certificates.Band.Band26P1J25
public import T26.Certificates.Band.Band26P1J26
public import T26.Certificates.Band.Band26P1J27
public import T26.Certificates.Band.Band26P1J28
public import T26.Certificates.Band.Band26P1J29
public import T26.Certificates.Band.Band26P1J30
public import T26.Certificates.Band.Band26P1J31
public import T26.Certificates.Band.Band26P1J32
public import T26.Certificates.Band.Band26P1J33
public import T26.Certificates.Band.Band26P1J34
public import T26.Certificates.Band.Band26P1J35
public import T26.Certificates.Band.Band26P1J36
public import T26.Certificates.Band.Band26P1J37
public import T26.Certificates.Band.Band26P1J38
public import T26.Certificates.Band.Band26P1J39
public import T26.Certificates.Band.Band26P1J40
public import T26.Certificates.Band.Band26P1J41
public import T26.Certificates.Band.Band26P1J42
public import T26.Certificates.Band.Band26P1J43
@[expose] public section
open T26 T26.Axes T26.Rims T26.Words G16.Production Angles26P1
namespace Radials26P1
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def reg : Files := (((((Band26P1J0.registers ++ Band26P1J1.registers) ++ (Band26P1J2.registers ++ (Band26P1J3.registers ++ Band26P1J4.registers))) ++ ((Band26P1J5.registers ++ (Band26P1J6.registers ++ Band26P1J7.registers)) ++ (Band26P1J8.registers ++ (Band26P1J9.registers ++ Band26P1J10.registers)))) ++ (((Band26P1J11.registers ++ Band26P1J12.registers) ++ (Band26P1J13.registers ++ (Band26P1J14.registers ++ Band26P1J15.registers))) ++ ((Band26P1J16.registers ++ (Band26P1J17.registers ++ Band26P1J18.registers)) ++ (Band26P1J19.registers ++ (Band26P1J20.registers ++ Band26P1J21.registers))))) ++ ((((Band26P1J22.registers ++ Band26P1J23.registers) ++ (Band26P1J24.registers ++ (Band26P1J25.registers ++ Band26P1J26.registers))) ++ ((Band26P1J27.registers ++ (Band26P1J28.registers ++ Band26P1J29.registers)) ++ (Band26P1J30.registers ++ (Band26P1J31.registers ++ Band26P1J32.registers)))) ++ (((Band26P1J33.registers ++ Band26P1J34.registers) ++ (Band26P1J35.registers ++ (Band26P1J36.registers ++ Band26P1J37.registers))) ++ ((Band26P1J38.registers ++ (Band26P1J39.registers ++ Band26P1J40.registers)) ++ (Band26P1J41.registers ++ (Band26P1J42.registers ++ Band26P1J43.registers))))))
theorem good : Files.Good reg Outer26P1.tab Band26P1J0.rad := (Files.add (Files.add (Files.add (Files.add (Files.add Band26P1J0.accepted Band26P1J1.accepted) (Files.add Band26P1J2.accepted (Files.add Band26P1J3.accepted Band26P1J4.accepted))) (Files.add (Files.add Band26P1J5.accepted (Files.add Band26P1J6.accepted Band26P1J7.accepted)) (Files.add Band26P1J8.accepted (Files.add Band26P1J9.accepted Band26P1J10.accepted)))) (Files.add (Files.add (Files.add Band26P1J11.accepted Band26P1J12.accepted) (Files.add Band26P1J13.accepted (Files.add Band26P1J14.accepted Band26P1J15.accepted))) (Files.add (Files.add Band26P1J16.accepted (Files.add Band26P1J17.accepted Band26P1J18.accepted)) (Files.add Band26P1J19.accepted (Files.add Band26P1J20.accepted Band26P1J21.accepted))))) (Files.add (Files.add (Files.add (Files.add Band26P1J22.accepted Band26P1J23.accepted) (Files.add Band26P1J24.accepted (Files.add Band26P1J25.accepted Band26P1J26.accepted))) (Files.add (Files.add Band26P1J27.accepted (Files.add Band26P1J28.accepted Band26P1J29.accepted)) (Files.add Band26P1J30.accepted (Files.add Band26P1J31.accepted Band26P1J32.accepted)))) (Files.add (Files.add (Files.add Band26P1J33.accepted Band26P1J34.accepted) (Files.add Band26P1J35.accepted (Files.add Band26P1J36.accepted Band26P1J37.accepted))) (Files.add (Files.add Band26P1J38.accepted (Files.add Band26P1J39.accepted Band26P1J40.accepted)) (Files.add Band26P1J41.accepted (Files.add Band26P1J42.accepted Band26P1J43.accepted))))))
def lstrue : List Line := (((((r0d0 ++ (r1d0 ++ r2d0)) ++ ((r3d0 ++ r4d0) ++ (r5d0 ++ r6d0))) ++ ((r7d0 ++ (r8d0 ++ r9d0)) ++ ((r10d0 ++ r11d0) ++ (r12d0 ++ r13d0)))) ++ (((r14d0 ++ (r15d0 ++ r16d0)) ++ ((r17d0 ++ r18d0) ++ (r19d0 ++ r20d0))) ++ ((r21d0 ++ (r22d0 ++ r23d0)) ++ ((r24d0 ++ r25d0) ++ (r26d0 ++ r27d0))))) ++ ((((r28d0 ++ (r29d0 ++ r30d0)) ++ ((r31d0 ++ r32d0) ++ (r33d0 ++ r34d0))) ++ ((r35d0 ++ (r36d0 ++ r37d0)) ++ ((r38d0 ++ r39d0) ++ (r40d0 ++ r41d0)))) ++ (((r42d0 ++ (r43d0 ++ r44d0)) ++ ((r45d0 ++ r46d0) ++ (r47d0 ++ r48d0))) ++ (((r49d0 ++ r50d0) ++ (r51d0 ++ r52d0)) ++ ((r53d0 ++ r54d0) ++ (r55d0 ++ r56d0))))))
theorem passtrue : lstrue.all (fun l => l.fits axis true) = true := by
  simp only [lstrue,List.all_append,legalr0d0,legalr1d0,legalr2d0,legalr3d0,legalr4d0,legalr5d0,legalr6d0,legalr7d0,legalr8d0,legalr9d0,legalr10d0,legalr11d0,legalr12d0,legalr13d0,legalr14d0,legalr15d0,legalr16d0,legalr17d0,legalr18d0,legalr19d0,legalr20d0,legalr21d0,legalr22d0,legalr23d0,legalr24d0,legalr25d0,legalr26d0,legalr27d0,legalr28d0,legalr29d0,legalr30d0,legalr31d0,legalr32d0,legalr33d0,legalr34d0,legalr35d0,legalr36d0,legalr37d0,legalr38d0,legalr39d0,legalr40d0,legalr41d0,legalr42d0,legalr43d0,legalr44d0,legalr45d0,legalr46d0,legalr47d0,legalr48d0,legalr49d0,legalr50d0,legalr51d0,legalr52d0,legalr53d0,legalr54d0,legalr55d0,legalr56d0,Bool.and_self]
def lsfalse : List Line := ((((((r0d1 ++ (r0d2 ++ r1d1)) ++ ((r1d2 ++ r2d1) ++ (r2d2 ++ r3d1))) ++ ((r3d2 ++ (r4d1 ++ r4d2)) ++ ((r5d1 ++ r5d2) ++ (r6d1 ++ r6d2)))) ++ (((r7d1 ++ (r7d2 ++ r8d1)) ++ ((r8d2 ++ r9d1) ++ (r9d2 ++ r10d1))) ++ ((r10d2 ++ (r11d1 ++ r11d2)) ++ ((r12d1 ++ r12d2) ++ (r13d1 ++ r13d2))))) ++ ((((r14d1 ++ (r14d2 ++ r15d1)) ++ ((r15d2 ++ r16d1) ++ (r16d2 ++ r17d1))) ++ ((r17d2 ++ (r18d1 ++ r18d2)) ++ ((r19d1 ++ r19d2) ++ (r20d1 ++ r20d2)))) ++ (((r21d1 ++ (r21d2 ++ r22d1)) ++ ((r22d2 ++ r23d1) ++ (r23d2 ++ r24d1))) ++ (((r24d2 ++ r25d1) ++ (r25d2 ++ r26d1)) ++ ((r26d2 ++ r27d1) ++ (r27d2 ++ r28d1)))))) ++ (((((r28d2 ++ (r29d1 ++ r29d2)) ++ ((r30d1 ++ r30d2) ++ (r31d1 ++ r31d2))) ++ ((r32d1 ++ (r32d2 ++ r33d1)) ++ ((r33d2 ++ r34d1) ++ (r34d2 ++ r35d1)))) ++ (((r35d2 ++ (r36d1 ++ r36d2)) ++ ((r37d1 ++ r37d2) ++ (r38d1 ++ r38d2))) ++ ((r39d1 ++ (r39d2 ++ r40d1)) ++ ((r40d2 ++ r41d1) ++ (r41d2 ++ r42d1))))) ++ ((((r42d2 ++ (r43d1 ++ r43d2)) ++ ((r44d1 ++ r44d2) ++ (r45d1 ++ r45d2))) ++ ((r46d1 ++ (r46d2 ++ r47d1)) ++ ((r47d2 ++ r48d1) ++ (r48d2 ++ r49d1)))) ++ (((r49d2 ++ (r50d1 ++ r50d2)) ++ ((r51d1 ++ r51d2) ++ (r52d1 ++ r52d2))) ++ (((r53d1 ++ r53d2) ++ (r54d1 ++ r54d2)) ++ ((r55d1 ++ r55d2) ++ (r56d1 ++ r56d2)))))))
theorem passfalse : lsfalse.all (fun l => l.fits axis false) = true := by
  simp only [lsfalse,List.all_append,legalr0d1,legalr0d2,legalr1d1,legalr1d2,legalr2d1,legalr2d2,legalr3d1,legalr3d2,legalr4d1,legalr4d2,legalr5d1,legalr5d2,legalr6d1,legalr6d2,legalr7d1,legalr7d2,legalr8d1,legalr8d2,legalr9d1,legalr9d2,legalr10d1,legalr10d2,legalr11d1,legalr11d2,legalr12d1,legalr12d2,legalr13d1,legalr13d2,legalr14d1,legalr14d2,legalr15d1,legalr15d2,legalr16d1,legalr16d2,legalr17d1,legalr17d2,legalr18d1,legalr18d2,legalr19d1,legalr19d2,legalr20d1,legalr20d2,legalr21d1,legalr21d2,legalr22d1,legalr22d2,legalr23d1,legalr23d2,legalr24d1,legalr24d2,legalr25d1,legalr25d2,legalr26d1,legalr26d2,legalr27d1,legalr27d2,legalr28d1,legalr28d2,legalr29d1,legalr29d2,legalr30d1,legalr30d2,legalr31d1,legalr31d2,legalr32d1,legalr32d2,legalr33d1,legalr33d2,legalr34d1,legalr34d2,legalr35d1,legalr35d2,legalr36d1,legalr36d2,legalr37d1,legalr37d2,legalr38d1,legalr38d2,legalr39d1,legalr39d2,legalr40d1,legalr40d2,legalr41d1,legalr41d2,legalr42d1,legalr42d2,legalr43d1,legalr43d2,legalr44d1,legalr44d2,legalr45d1,legalr45d2,legalr46d1,legalr46d2,legalr47d1,legalr47d2,legalr48d1,legalr48d2,legalr49d1,legalr49d2,legalr50d1,legalr50d2,legalr51d1,legalr51d2,legalr52d1,legalr52d2,legalr53d1,legalr53d2,legalr54d1,legalr54d2,legalr55d1,legalr55d2,legalr56d1,legalr56d2,Bool.and_self]
def rates : Radials := ⟨Outer26P1.tab,Band26P1J0.rad,reg,fun k => if k then lstrue else lsfalse,axis⟩
theorem paid : Paid rates := by
  refine ⟨Outer26P1.cert,good,?_⟩
  intro main
  cases main
  · exact List.all_eq_true.mp passfalse
  · exact List.all_eq_true.mp passtrue
end
end Radials26P1
