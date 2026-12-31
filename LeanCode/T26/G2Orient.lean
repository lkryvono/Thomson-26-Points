module
public import T26.G2Entry
@[expose] public section
noncomputable section
namespace X3.Registry
open T26 T26.Assembly T26.Census T26.CaseGeometry T26.Market T26.Rims G16 G16.Bridge Finset
set_option Elab.async false
set_option maxHeartbeats 240000
set_option maxRecDepth 4500
variable {Y : Config} {A : Faceted Y} {i : Point} {v : ℕ → Point} {w : ℕ}
theorem part (A : Faceted Y) (k : ℕ) (s : Finset Point) : ∑ j ∈ s, Census.one k (color A j) ≤ n A k := by
  change _ ≤ ∑ j : Point, Census.one k (color A j)
  exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => Nat.zero_le _)
theorem limited (a : Actual A) (v : HasWord A i w) (k : ℕ) :
    countAt (h w) (item w) k ≤ n A k := by
  obtain ⟨len,u,s,p⟩ := v
  have no : i ∉ A.neighbors i := fun h => a.ready.sphere.ne ((A.neighbor_iff ..).mp h) rfl
  have b : ∑ j ∈ insert i (A.neighbors i), Census.one k (color A j) ≤ n A k :=
    part A _ _
  rw [sum_insert no,sumv s] at b
  rw [countAt,Card.totalEq]
  apply le_trans (le_of_eq ?_) b
  rw [len] at p ⊢
  exact congrArg (Census.one k (color A i) + ·) (sum_congr rfl fun j hj => congrArg (Census.one k) (p j (mem_range.mp hj)))

def digit (C x j : ℕ) := (x/C^j)%C
theorem code (u : ℕ → ℕ) (C m : ℕ) (ok : ∀ j<m, u j<C) :
    ∃ x<C^m, ∀ j<m, digit C x j=u j := by
  induction m generalizing u with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ m ih =>
    obtain ⟨x,b,e⟩ := ih (fun j => u (j+1)) (fun j hj => ok _ (by omega))
    have low := ok 0 (by omega)
    have pos : 0<C := by omega
    refine ⟨u 0+C*x,?_,?_⟩
    · rw [pow_succ']
      exact lt_of_lt_of_le (show u 0+C*x<C*(x+1) by rw [Nat.mul_add,Nat.mul_one];omega)
        (Nat.mul_le_mul_left C b)
    rintro (_|j) hj
    · simp [digit,Nat.mod_eq_of_lt low]
    · rw [digit,pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt low,zero_add]
      exact e _ (by omega)

def source (C m : ℕ) := if m=8 then 4 else C
def lookup (f : Data) (n C m x r : ℕ) :=
  let u := digit (source C m) x
  let w := f (r/16)
  !Rotate.admiss m u || Nat.blt 1 (countAt m u 4) ||
  (Nat.blt (r/16) n && Nat.beq (h w) m &&
  (List.range m).all fun j => Nat.beq (item w j)
    (u ((r%8 + (bif r.testBit 3 then m-j%m else j%m))%m)))
def Checks (f : Data) (n C m a b : ℕ) :=
  ∀ x, a≤x → x<b → ∃ r, lookup f n C m x r=true
theorem sample {f n C m} (a z : ℕ) (data : ℕ)
    (b : T26.Lanes.every (fun i => lookup f n C m (a+i) (_root_.Speed.field data 18 i)) z=true) :
    Checks f n C m a (a+z) := by
  intro x l u
  have e := Lanes.all_true b (x-a) (by omega)
  rw [Nat.add_sub_of_le l] at e
  exact ⟨_,e⟩
theorem concat {f n C m a b} (k : ℕ) (p : Checks f n C m a k) (q : Checks f n C m k b) :
    Checks f n C m a b := by
  intro x l r
  rcases Nat.lt_or_ge x k with h|h
  · exact p _ l h
  · exact q _ h r

def Complete (f : Data) (n C : ℕ) := ∀ m, 4≤m → m<C+4 → Checks f n C m 0 (source C m ^ m)
theorem rotated {v : ℕ → Point} {m : ℕ} (a : Actual A)
    (wh : Wheel A i v) (e : m=deg A i) (d : ℕ → ℕ) (he : ∀ j<m,d j = color A (v j))
    (k : ℕ) (r : Bool)
    (len : h w=m) (u : ∀ j<m, item w j=d ((k+(bif r then m-j%m else j%m))%m)) :
    HasWord A i w := by
  subst m
  refine ⟨len,_,Rotate.rotated wh k r,?_⟩
  rw [len]
  intro j hj
  exact (u _ hj).trans (he _ (Nat.mod_lt _ (by omega)))

theorem choose {f N C} (a : Actual A) (colors : ∀ i, color A i<C) (few : n A 4 ≤ 1)
    (ok : Complete f N C) (i : Point) : ∃ j<N, HasWord A i (f j) := by
  obtain ⟨v,q⟩ := wheel_exists a.ready i
  have cm := colors i
  have lo : 4 ≤ deg A i := a.ready.four i
  have hi : deg A i<C+4 := by unfold color at cm;omega
  have eps : ∀ j<deg A i, color A (v j)<source C (deg A i) := by
    intro j hj
    unfold source
    split
    · rename_i e
      have c : color A i=4 := by unfold color;omega
      have p := a.max (v j)
      have ne : i≠v j := a.ready.sphere.ne (q.edge j)
      by_contra g
      have v4 : color A (v j)=4 := by unfold color at *;omega
      have h : ∑ y ∈ ({i,v j} : Finset _), Census.one 4 (color A y) ≤ n A 4 :=
        part A _ _
      rw [sum_insert (by simpa using ne : i ∉ ({v j} : Finset _)),sum_singleton,c,v4] at h
      change 1+1 ≤ n A 4 at h
      omega
    exact colors _
  obtain ⟨x,hx,p⟩ := code (fun j => color A (v j)) _ _ eps
  obtain ⟨r,hr⟩ := ok _ lo hi x (Nat.zero_le _) hx
  have gd := Rotate.allowed a q _ p
  let d := digit (source C (deg A i)) x
  have ct : countAt (deg A i) d 4 ≤ 1 := by
    have s := Rotate.rotated q 0 false
    have no : i ∉ A.neighbors i := fun h => a.ready.sphere.ne ((A.neighbor_iff ..).mp h) rfl
    have t : ∑ y ∈ insert i (A.neighbors i), Census.one 4 (color A y) ≤ n A 4 :=
      part A _ _
    rw [sum_insert no,sumv s] at t
    rw [countAt,Card.totalEq]
    apply le_trans (le_of_eq ?_) (t.trans few)
    refine congrArg (Census.one 4 (color A i) + ·) (sum_congr rfl ?_)
    intro j hj
    have b := mem_range.mp hj
    simp [d,p j b,Rotate.shifted,Nat.mod_eq_of_lt b]
  simp only [lookup,gd,Bool.not_true,Bool.false_or,decide_eq_true_eq,Bool.or_eq_true,
    Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,List.all_eq_true,List.mem_range] at hr
  rcases hr with bad | ⟨⟨lt,len⟩,good⟩
  · exact (not_lt_of_ge ct bad).elim
  exact ⟨_,lt,rotated a q rfl _ p _ _ len good⟩
