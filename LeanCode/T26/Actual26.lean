module
public import T26.Buckets
public import T26.R6.P12
@[expose] public section
open Finset T26 T26.Assembly T26.CaseGeometry T26.Search T26.Search.Surface T26.Census
namespace X3
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
def decode (z : ℕ) := Packed.Pilot.Batch.profile (z%32) (z/32%32) (z/1024)
theorem arithmetic (a b c d e : ℕ) (u : a+b+c+d+e=26) (w : b+2*a=12+d+2*e) :
    let k := code a d e
    k%32=a ∧ k/32%32=d ∧ k/1024=e ∧ decode k=⟨a,b,c,d,e⟩ := by
  dsimp only [code,decode,Packed.Pilot.Batch.profile]
  have ab : (a + 32*d + 1024*e)/32 = d + 32*e := by omega
  rw [ab, show (d+32*e)%32=d by omega, show (a+32*d+1024*e)/1024=e by omega, show (a+32*d+1024*e)%32=a by omega]
  refine ⟨rfl,rfl,rfl,?_⟩
  congr 1 <;> omega
variable {Y : Config} {A : Faceted Y}
theorem atDegree (a : Actual A) (q : ℕ) :
    n A q = count A.atlas (q+4) := by
  change (∑ i, Census.one q (color A i)) = _
  unfold T26.Search.Surface.count
  conv_rhs => rw [← Nat.mul_one (Finset.card _),← Finset.sum_const_nat (f:=fun _ => 1) (by intros; rfl),Finset.sum_filter]
  apply sum_congr rfl
  intro i _
  rw [A.nbr_eq]
  have low : 4 ≤ deg A i := a.ready.four i
  change Census.one q (deg A i-4) = if deg A i=q+4 then 1 else 0
  unfold Census.one
  split_ifs <;> omega
theorem profile (a : Actual A) :
    index A%32 = n A 0 ∧ index A/32%32 = n A 3 ∧ index A/1024 = n A 4 ∧
    decode (index A) = classOf A.atlas := by
  have v := arithmetic _ _ _ _ _ (Census.counts a.ready a.max).1
      (Census.complete a.ready a.max a.eight).2.1
  refine ⟨v.1,v.2.1,v.2.2.1,v.2.2.2.trans ?_⟩
  exact congrArg (fun (t : Tables26) => t) (by
    unfold classOf
    exact congrArg (fun (t : Tables26) => t)
      (by rw [atDegree a 0,atDegree a 1,atDegree a 2,atDegree a 3,atDegree a 4]))
theorem two (a : Actual A) (h : index A ∈ Buckets.Plane) : False := by
  obtain ⟨x,y⟩ := Buckets.ranges.1 _ h
  obtain ⟨_,u,v,_⟩ := profile a
  rw [v,eight_count] at x
  rw [u,atDegree a 3,T26.Search.Surface.count] at y
  have eq : A.atlas.nbr = A.neighbors := funext A.nbr_eq
  rw [eq] at y
  exact T26.Wide.T.two T26.Wide.T.continuous T26.Wide.T.certified A a.minimal a.bounds a.ready a.max x y
end
end X3
