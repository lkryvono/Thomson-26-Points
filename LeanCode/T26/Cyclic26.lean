module
public import T26.Settlement
@[expose] public section
open Finset T26 T26.Assembly T26.Census T26.CaseGeometry T26.Search T26.Search.Surface T26.Search.Packed Star
namespace X3
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {Y : Config} {A : Faceted Y} {i : Point} {M : Hull27.Atlas} {v u : ℕ → Point}
def step (h k : ℕ) (f : Bool) (j : ℕ) := (if f then k+h-j else k+j)%h
theorem turn (o : Run.Orient A M) (r : ring M i u) :
    ring A.atlas i u := by
  rcases o with rfl|rfl
  · exact r
  · obtain ⟨p,q,f,t⟩ := r
    refine ⟨p,q,!f,?_⟩
    cases f <;> exact t
theorem ids (o : Run.Orient A M) (i : Point) : (M.nbr i).card = deg A i := by
  rcases o with rfl|rfl <;> exact congrArg Finset.card (A.nbr_eq _)
theorem cyclic (a : Actual A) (w : Spin A i v) (r : ring A.atlas i u) :
    ∃ k < deg A i, ∃ f, ∀ j<deg A i, u j = v (step (deg A i) k f j) := by
  obtain ⟨e,_,f,z⟩ := r
  rw [A.nbr_eq] at e z
  have pos : 0<deg A i := lt_of_lt_of_le (by decide : 0<4) (a.ready.four i)
  have m : u 0 ∈ A.neighbors i := (A.neighbor_iff ..).mpr (e 0 pos)
  rw [← w.entire] at m
  obtain ⟨k,h,y⟩ := mem_image.mp m
  obtain ⟨F,B,fw,bw,g,t⟩ : ∃ F B : Point → Point,
      (∀ j, F (v j)=v (j+1)) ∧ (∀ j, B (v (j+1))=v j) ∧
      ∃ g : Bool, ∀ j<deg A i, (if g then B (u j) else F (u j))=u ((j+1)%deg A i) := by
    rcases w.turns with fw|rv
    · exact ⟨fun x => A.atlas.turn x i,fun x => A.atlas.turn i x,fun j => (fw j).1,fun j => (fw j).2,f,z⟩
    · refine ⟨fun x => A.atlas.turn i x,fun x => A.atlas.turn x i,fun j => (rv j).1,fun j => (rv j).2,!f,?_⟩
      cases f <;> exact z
  clear z f
  refine ⟨k,mem_range.mp h,g,?_⟩
  intro j hj
  unfold step
  rw [w.wrap]
  induction j with
  | zero =>
    cases g
    · exact y.symm
    · exact
        (y.symm.trans ((w.wrap k).symm.trans ((congrArg v (Nat.add_mod_right k (deg A i))).symm.trans (w.wrap _))))
  | succ j ih =>
    have t := t j (show j<deg A i by omega)
    rw [show (j+1)%deg A i=j+1 from Nat.mod_eq_of_lt hj, ih (by omega)] at t
    cases g
    · exact t.symm.trans (fw _)
    · simp only [if_true] at t ⊢
      rw [show k+deg A i-j=k+deg A i-(j+1)+1 by omega] at t
      exact t.symm.trans (bw _)
theorem digits {a b : ℕ → ℕ} {n : ℕ} (e : ∀ j<n,a j=b j) : numeral a n=numeral b n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral,numeral,ih (fun j h => e j (by omega)),e n (by omega)]
end
end X3
