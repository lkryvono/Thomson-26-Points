module
meta import T26Reader
public import T26.Twin.StarMask

public import T26.Twin.Entry
@[expose] public section
open T26.Search
set_option Elab.async false
set_option maxHeartbeats 130000
set_option maxRecDepth 1500
namespace T26.Twin.Search.Packed.Star
noncomputable section
variable (t : Tables26) (s : State26) (w r f g v h u : Nat)
theorem priceAt :
    (tw_rootBill t s ⟨w,ones26 w,r,f,g,v⟩ ⟨h,0⟩ u).key=(instanceOf t s w r f g v h).query u := by
  rw [liftRoot,param,converted]
theorem generalKey (x : Star26) (o : x.one=ones26 x.width) :
    (tw_rootBill t s x ⟨h,0⟩ u).key=(Job.mk t s x h).query u := by
  cases x with
  | mk w z r f g v =>
    change z=ones26 w at o
    subst z
    exact priceAt t s w r f g v h u
theorem priceKey (b : Size26) (d : Data26) :
    (tw_rootBill t (spreadStars s b) (billInputs b d) ⟨s.active,0⟩ u).key =
      (input t b d s).query u :=
  generalKey t (spreadStars s b) s.active u (billInputs b d) rfl

def payment (t : Tables26) (b : Size26) (d : Data26) (run : Run26) :=
  let p := grouped run b d
  tw_rootBill t (spreadStars p b) (billInputs b d) ⟨p.active,0⟩ (radius t)

theorem highRoot (b : Size26) (d : Data26) (run : Run26)
    (pf : t.d8≤1) (hi : 0<t.d8 ∨ 0<t.d7) : payment t b d run = tw_price26 t b d run := by
  have sm := pf
  have e : radius t = Nat.add (Nat.mul t.d8 256) 255 := by
    rcases (show t.d8=0 ∨ t.d8=1 by omega) with z|z
    · simp [radius,rootDegree,z,show t.d7>0 by omega]
    · simp [radius,rootDegree,z]
  unfold payment
  rw [e,old]
  rfl
end
end T26.Twin.Search.Packed.Star
