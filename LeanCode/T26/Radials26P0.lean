module
public import T26.Certificates.Stock.Stock13
public import T26.Angles26P0
public import T26.Certificates.Band.Band26P0J0
public import T26.Certificates.Band.Band26P0J1
public import T26.Certificates.Band.Band26P0J2
public import T26.Certificates.Band.Band26P0J3
public import T26.Certificates.Band.Band26P0J4
public import T26.Certificates.Band.Band26P0J5
public import T26.Certificates.Band.Band26P0J6
public import T26.Certificates.Band.Band26P0J7
public import T26.Certificates.Band.Band26P0J8
public import T26.Certificates.Band.Band26P0J9
public import T26.Certificates.Band.Band26P0J10
public import T26.Certificates.Band.Band26P0J11
public import T26.Certificates.Band.Band26P0J12
public import T26.Certificates.Band.Band26P0J13
public import T26.Certificates.Band.Band26P0J14
public import T26.Certificates.Band.Band26P0J15
public import T26.Certificates.Band.Band26P0J16
public import T26.Certificates.Band.Band26P0J17
public import T26.Certificates.Band.Band26P0J18
public import T26.Certificates.Band.Band26P0J19
public import T26.Certificates.Band.Band26P0J20
public import T26.Certificates.Band.Band26P0J21
public import T26.Certificates.Band.Band26P0J22
public import T26.Certificates.Band.Band26P0J23
public import T26.Certificates.Band.Band26P0J24
public import T26.Certificates.Band.Band26P0J25
public import T26.Certificates.Band.Band26P0J26
public import T26.Certificates.Band.Band26P0J27
public import T26.Certificates.Band.Band26P0J28
public import T26.Certificates.Band.Band26P0J29
public import T26.Certificates.Band.Band26P0J30
public import T26.Certificates.Band.Band26P0J31
public import T26.Certificates.Band.Band26P0J32
public import T26.Certificates.Band.Band26P0J33
public import T26.Certificates.Band.Band26P0J34
public import T26.Certificates.Band.Band26P0J35
public import T26.Certificates.Band.Band26P0J36
public import T26.Certificates.Band.Band26P0J37
public import T26.Certificates.Band.Band26P0J38
public import T26.Certificates.Band.Band26P0J39
public import T26.Certificates.Band.Band26P0J40
public import T26.Certificates.Band.Band26P0J41
public import T26.Certificates.Band.Band26P0J42
public import T26.Certificates.Band.Band26P0J43
public import T26.Certificates.Band.Band26P0J44
@[expose] public section
open T26 T26.Axes T26.Rims T26.Words G16.Production Angles26P0
namespace Radials26P0
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
def reg : Files := (((((Band26P0J0.registers ++ Band26P0J1.registers) ++ (Band26P0J2.registers ++ (Band26P0J3.registers ++ Band26P0J4.registers))) ++ ((Band26P0J5.registers ++ (Band26P0J6.registers ++ Band26P0J7.registers)) ++ (Band26P0J8.registers ++ (Band26P0J9.registers ++ Band26P0J10.registers)))) ++ (((Band26P0J11.registers ++ Band26P0J12.registers) ++ (Band26P0J13.registers ++ (Band26P0J14.registers ++ Band26P0J15.registers))) ++ ((Band26P0J16.registers ++ (Band26P0J17.registers ++ Band26P0J18.registers)) ++ (Band26P0J19.registers ++ (Band26P0J20.registers ++ Band26P0J21.registers))))) ++ ((((Band26P0J22.registers ++ Band26P0J23.registers) ++ (Band26P0J24.registers ++ (Band26P0J25.registers ++ Band26P0J26.registers))) ++ ((Band26P0J27.registers ++ (Band26P0J28.registers ++ Band26P0J29.registers)) ++ (Band26P0J30.registers ++ (Band26P0J31.registers ++ Band26P0J32.registers)))) ++ (((Band26P0J33.registers ++ (Band26P0J34.registers ++ Band26P0J35.registers)) ++ (Band26P0J36.registers ++ (Band26P0J37.registers ++ Band26P0J38.registers))) ++ ((Band26P0J39.registers ++ (Band26P0J40.registers ++ Band26P0J41.registers)) ++ (Band26P0J42.registers ++ (Band26P0J43.registers ++ Band26P0J44.registers))))))
theorem good : Files.Good reg Outer26P0.tab Band26P0J0.rad := (Files.add (Files.add (Files.add (Files.add (Files.add Band26P0J0.accepted Band26P0J1.accepted) (Files.add Band26P0J2.accepted (Files.add Band26P0J3.accepted Band26P0J4.accepted))) (Files.add (Files.add Band26P0J5.accepted (Files.add Band26P0J6.accepted Band26P0J7.accepted)) (Files.add Band26P0J8.accepted (Files.add Band26P0J9.accepted Band26P0J10.accepted)))) (Files.add (Files.add (Files.add Band26P0J11.accepted Band26P0J12.accepted) (Files.add Band26P0J13.accepted (Files.add Band26P0J14.accepted Band26P0J15.accepted))) (Files.add (Files.add Band26P0J16.accepted (Files.add Band26P0J17.accepted Band26P0J18.accepted)) (Files.add Band26P0J19.accepted (Files.add Band26P0J20.accepted Band26P0J21.accepted))))) (Files.add (Files.add (Files.add (Files.add Band26P0J22.accepted Band26P0J23.accepted) (Files.add Band26P0J24.accepted (Files.add Band26P0J25.accepted Band26P0J26.accepted))) (Files.add (Files.add Band26P0J27.accepted (Files.add Band26P0J28.accepted Band26P0J29.accepted)) (Files.add Band26P0J30.accepted (Files.add Band26P0J31.accepted Band26P0J32.accepted)))) (Files.add (Files.add (Files.add Band26P0J33.accepted (Files.add Band26P0J34.accepted Band26P0J35.accepted)) (Files.add Band26P0J36.accepted (Files.add Band26P0J37.accepted Band26P0J38.accepted))) (Files.add (Files.add Band26P0J39.accepted (Files.add Band26P0J40.accepted Band26P0J41.accepted)) (Files.add Band26P0J42.accepted (Files.add Band26P0J43.accepted Band26P0J44.accepted))))))
def lstrue : List Line := (((((r0d0 ++ r1d0) ++ (r2d0 ++ r3d0)) ++ ((r4d0 ++ r5d0) ++ (r6d0 ++ r7d0))) ++ (((r8d0 ++ r9d0) ++ (r10d0 ++ r11d0)) ++ ((r12d0 ++ r13d0) ++ (r14d0 ++ r15d0)))) ++ ((((r16d0 ++ r17d0) ++ (r18d0 ++ r19d0)) ++ ((r20d0 ++ r21d0) ++ (r22d0 ++ r23d0))) ++ (((r24d0 ++ r25d0) ++ (r26d0 ++ r27d0)) ++ ((r28d0 ++ r29d0) ++ (r30d0 ++ (r31d0 ++ r32d0))))))
theorem passtrue : lstrue.all (fun l => l.fits axis true) = true := by
  simp only [lstrue,List.all_append,legalr0d0,legalr1d0,legalr2d0,legalr3d0,legalr4d0,legalr5d0,legalr6d0,legalr7d0,legalr8d0,legalr9d0,legalr10d0,legalr11d0,legalr12d0,legalr13d0,legalr14d0,legalr15d0,legalr16d0,legalr17d0,legalr18d0,legalr19d0,legalr20d0,legalr21d0,legalr22d0,legalr23d0,legalr24d0,legalr25d0,legalr26d0,legalr27d0,legalr28d0,legalr29d0,legalr30d0,legalr31d0,legalr32d0,Bool.and_self]
def lsfalse : List Line := ((((((r0d1 ++ r0d2) ++ (r1d1 ++ r1d2)) ++ ((r2d1 ++ r2d2) ++ (r3d1 ++ r3d2))) ++ (((r4d1 ++ r4d2) ++ (r5d1 ++ r5d2)) ++ ((r6d1 ++ r6d2) ++ (r7d1 ++ r7d2)))) ++ ((((r8d1 ++ r8d2) ++ (r9d1 ++ r9d2)) ++ ((r10d1 ++ r10d2) ++ (r11d1 ++ r11d2))) ++ (((r12d1 ++ r12d2) ++ (r13d1 ++ r13d2)) ++ ((r14d1 ++ r14d2) ++ (r15d1 ++ (r15d2 ++ r16d1)))))) ++ (((((r16d2 ++ r17d1) ++ (r17d2 ++ r18d1)) ++ ((r18d2 ++ r19d1) ++ (r19d2 ++ r20d1))) ++ (((r20d2 ++ r21d1) ++ (r21d2 ++ r22d1)) ++ ((r22d2 ++ r23d1) ++ (r23d2 ++ r24d1)))) ++ ((((r24d2 ++ r25d1) ++ (r25d2 ++ r26d1)) ++ ((r26d2 ++ r27d1) ++ (r27d2 ++ r28d1))) ++ (((r28d2 ++ r29d1) ++ (r29d2 ++ r30d1)) ++ ((r30d2 ++ r31d1) ++ (r31d2 ++ (r32d1 ++ r32d2)))))))
theorem passfalse : lsfalse.all (fun l => l.fits axis false) = true := by
  simp only [lsfalse,List.all_append,legalr0d1,legalr0d2,legalr1d1,legalr1d2,legalr2d1,legalr2d2,legalr3d1,legalr3d2,legalr4d1,legalr4d2,legalr5d1,legalr5d2,legalr6d1,legalr6d2,legalr7d1,legalr7d2,legalr8d1,legalr8d2,legalr9d1,legalr9d2,legalr10d1,legalr10d2,legalr11d1,legalr11d2,legalr12d1,legalr12d2,legalr13d1,legalr13d2,legalr14d1,legalr14d2,legalr15d1,legalr15d2,legalr16d1,legalr16d2,legalr17d1,legalr17d2,legalr18d1,legalr18d2,legalr19d1,legalr19d2,legalr20d1,legalr20d2,legalr21d1,legalr21d2,legalr22d1,legalr22d2,legalr23d1,legalr23d2,legalr24d1,legalr24d2,legalr25d1,legalr25d2,legalr26d1,legalr26d2,legalr27d1,legalr27d2,legalr28d1,legalr28d2,legalr29d1,legalr29d2,legalr30d1,legalr30d2,legalr31d1,legalr31d2,legalr32d1,legalr32d2,Bool.and_self]
def rates : Radials := ⟨Outer26P0.tab,Band26P0J0.rad,reg,fun k => if k then lstrue else lsfalse,axis⟩
theorem paid : Paid rates := by
  refine ⟨Outer26P0.cert,good,?_⟩
  intro main
  cases main
  · exact List.all_eq_true.mp passfalse
  · exact List.all_eq_true.mp passtrue
end
end Radials26P0
