module
public import T26.Market26
@[expose] public section
noncomputable section
namespace X3.Rotate
open T26 T26.CaseGeometry T26.Assembly T26.Rims T26.Census Finset
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 22000

def turn {Y : T26.Config} (A : Faceted Y) (i : T26.Label) (r : Bool) (x : T26.Label) :=
  bif r then A.atlas.turn i x else A.atlas.turn x i
def shifted (u : Nat → T26.Label) (n k : Nat) (r : Bool) (j : Nat) :=
  u ((k+(bif r then n-j%n else j%n))%n)

variable {Y : Config} {A : Faceted Y} {i : T26.Label} {u : Nat → T26.Label}

private theorem unique (n k : Nat) (r : Bool) (j l : Nat) (hj : j<n) (hl : l<n)
    (e : (k+(bif r then n-j else j))%n=(k+(bif r then n-l else l))%n) : j=l := by
  cases r
  · have eq : Nat.ModEq n (k+j) (k+l) := e
    exact (Nat.ModEq.add_left_cancel' k eq).eq_of_lt_of_lt hj hl
  · have eq : Nat.ModEq n (k+(n-j)) (k+(n-l)) := e
    have d := (Nat.ModEq.add_left_cancel' k eq).add_right (j+l)
    rw [show n-j+(j+l)=n+l by omega,show n-l+(j+l)=n+j by omega] at d
    exact ((Nat.ModEq.add_left_cancel' n d).eq_of_lt_of_lt hl hj).symm

private theorem initEq (n j k : Nat) (r : Bool) (b : j≤n) :
    (k+(bif r then n-j%n else j%n))%n = (k+(bif r then n-j else j))%n := by
  rcases Nat.lt_or_eq_of_le b with b|b
  · rw [Nat.mod_eq_of_lt b]
  · subst j
    cases r <;> simp only [cond_true,cond_false,Nat.mod_self,Nat.sub_zero,Nat.sub_self,Nat.add_zero,Nat.add_mod_right]

private theorem atStep (w : Wheel A i u) (k : Nat) (r : Bool) (j : Nat) (b : j ≤ deg A i) :
    shifted u (deg A i) k r j=u (k+(bif r then deg A i-j else j)) :=
  (congrArg u (initEq _ _ _ _ b)).trans (w.wrap _)

private theorem links (w : Wheel A i u) (k : Nat) (r : Bool) (j : Nat) (b : j<deg A i) :
    let v := shifted u (deg A i) k r
    turn A i r (v j) = v (j+1) ∧ turn A i (!r) (v (j+1)) = v j := by
  dsimp only
  rw [atStep w k r j b.le,atStep w k r (j+1) b]
  cases r
  · simp only [cond_false, Nat.add_assoc]
    exact ⟨w.next _,w.back _⟩
  · simp only [cond_true]
    rw [show k+(deg A i-j)=k+(deg A i-(j+1))+1 by omega]
    exact ⟨w.back _,w.next _⟩

theorem rotated (w : Wheel A i u) (k : Nat) (r : Bool) :
    Spin A i (shifted u (deg A i) k r) := by
  let n := deg A i
  let v := shifted u n k r
  have wrap (j : Nat) : v (j%n)=v j := by simp only [v,shifted,Nat.mod_mod]
  have positive : 0<n := by
    have a := w.edge 0
    exact card_pos.mpr ⟨_,(A.neighbor_iff ..).mpr a⟩
  have step (j : Nat) : turn A i r (v j) = v (j+1) ∧ turn A i (!r) (v (j+1)) = v j := by
    have h : turn A i r (v (j%n)) = v (j%n+1) ∧ turn A i (!r) (v (j%n+1)) = v (j%n) := links w k r _ (Nat.mod_lt j positive)
    have q : v (j%n+1) = v (j+1) :=
      (wrap _).symm.trans ((congrArg v (Nat.mod_add_mod j n 1)).trans (wrap _))
    rw [wrap,q] at h
    exact h
  have edge (j : Nat) : A.Edge i (v j) := w.edge _
  have full : (range n).image v = A.neighbors i := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨l,_,rfl⟩ := mem_image.mp hj
      exact (A.neighbor_iff ..).mpr (edge l)
    · rw [card_image_of_injOn,card_range]
      · exact le_rfl
      · intro j hj l hl e
        have bj : j<n := mem_range.mp hj
        have bl : l<n := mem_range.mp hl
        change v j=v l at e
        simp only [v,shifted,Nat.mod_eq_of_lt bj,Nat.mod_eq_of_lt bl] at e
        exact unique n k r j l bj bl (w.inj (mem_range.mpr (Nat.mod_lt _ positive))
          (mem_range.mpr (Nat.mod_lt _ positive)) e)
  

  have all : Set.InjOn v ↑(range n) := card_image_iff.mp (by rw [full,card_range];rfl)
  refine ⟨edge,wrap,all,full,?_⟩
  cases r
  · exact Or.inl step
  · exact Or.inr step

theorem tours : X3.Direction.Tours := by
  intro Y A i w _ h k r
  let v := shifted w (deg A i) k r
  have t := rotated h k r
  have sm (f : T26.Label → ℝ) :
      ∑ y ∈ A.neighbors i, f y = ∑ n ∈ range (deg A i), f (v n) := by
    conv_lhs => rw [← t.entire]
    exact sum_image t.inj
  have wrap : v (deg A i) = v 0 := by simpa using (t.wrap (deg A i)).symm
  refine ⟨t.edge,?_,wrap,sm,?_⟩
  · intro j
    have pos : 0<deg A i := card_pos.mpr ⟨_,(A.neighbor_iff ..).mpr (h.edge 0)⟩
    have z := links h k r _ (Nat.mod_lt j pos)
    dsimp only at z
    have q : v (j%deg A i+1) = v (j+1) :=
      (t.wrap _).symm.trans ((congrArg v (Nat.mod_add_mod j _ 1)).trans (t.wrap _))
    change turn A i r (v _) = v _ ∧ turn A i (!r) (v _) = v _ at z
    rw [q] at z
    unfold v at *
    rw [t.wrap] at z
    cases r
    · exact z.1
    · exact z.2
  intro f
  cases r
  · exact sm _
  · rw [sm]
    have e := sum_range_succ' (fun j => f (v j)) (deg A i)
    rw [sum_range_succ,wrap] at e
    exact add_right_cancel e
