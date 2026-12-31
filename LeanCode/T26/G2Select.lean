module
public import T26.Rotation26
@[expose] public section
open Finset T26 T26.Assembly T26.Census T26.Search T26.CaseGeometry T26.Rims
namespace X3.Rotate
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
variable {Y : Config} {A : Faceted Y} {i : Point} {v : ℕ → Point}
def Pick (p : Market.Page) (A : Faceted Y) (i : Point) :=
  ∃ j<p.length, p.h j = deg A i ∧ ∃ v, Spin A i v ∧ ∀ t<p.h j, p.u j t=color A (v t)

def scans (p : Market.Page) (n : ℕ) (u : ℕ → ℕ) :=
  (List.range p.length).any fun j => Nat.beq (p.h j) n &&
   (List.range n).any fun k => [false,true].any fun r =>
    (List.range n).all fun t => Nat.beq (p.u j t) (u ((k+(bif r then n-t%n else t%n))%n))

theorem selected (w : Wheel A i v) (p : Market.Page) {u : ℕ → ℕ}
    (hu : ∀ j<deg A i, u j=color A (v j))
    (ok : scans p (deg A i) u=true) : Pick p A i := by
  simp only [scans,List.any_eq_true,List.mem_range,Bool.and_eq_true,Nat.beq_eq,List.all_eq_true] at ok
  obtain ⟨j,hj,e,k,_,r,_,hit⟩ := ok
  refine ⟨j,hj,e,_,rotated w k r,?_⟩
  rw [e]
  intro t ht
  exact (hit _ ht).trans (hu _ (Nat.mod_lt _ (by omega)))

def admiss (n : ℕ) (u : ℕ → ℕ) :=
  (List.range n).all fun j => !(Nat.beq (u j) 0 && (Nat.beq n 4 || Nat.beq (u ((j+1)%n)) 0))

theorem allowed (a : Actual A) (w : Wheel A i v) (u : ℕ → ℕ) (hu : ∀ j<deg A i, u j=color A (v j)) :
    admiss (deg A i) u=true := by
  apply List.all_eq_true.mpr
  intro j hj
  have b := List.mem_range.mp hj
  have p := w.edge j
  have g := a.ready
  obtain ⟨k,t⟩ := A.pure_atlas g.geo.admiss (by norm_num) g.geo.cap g.geo.facial (v j) i (g.sphere.rev p)
  have ex : A.Edge (v j) (v (j+1)) := by
    rw [← w.next,t.a.next];exact g.sphere.rev t.c.edge
  have l : deg A i = 4 → deg A (v j) ≠ 4 := g.independent i _ p
  have z : deg A (v j) = 4 → deg A (v (j+1)) ≠ 4 := g.independent _ _ ex
  have d1 : 4 ≤ deg A (v j) := g.four _
  have d2 : 4 ≤ deg A (v (j+1)) := g.four _
  simp only [Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Bool.and_eq_true,Bool.or_eq_true,Nat.beq_eq,hu _ b,
    hu _ (Nat.mod_lt (j+1) (show 0<deg A i by omega)),w.wrap,color]
  omega

def words (palette : List ℕ) : ℕ → List (List ℕ)
  | 0 => [[]]
  | n+1 => palette.flatMap fun i => (words palette n).map (i :: ·)
theorem listCover (u : ℕ → ℕ) (palette : List ℕ) (n : ℕ)
    (ok : ∀ j<n, u j∈palette) :
    ∃ ys ∈ words palette n, ∀ j<n, ys.getD j 0=u j := by
  induction n generalizing u with
  | zero => exact ⟨[],by simp [words],fun j h => by omega⟩
  | succ n ih =>
    obtain ⟨ys,a,b⟩ := ih (fun j => u (j+1)) (fun j h => ok _ (by omega))
    refine ⟨u 0::ys,List.mem_flatMap.mpr ⟨_,ok 0 (by omega),List.mem_map.mpr ⟨ys,a,rfl⟩⟩,?_⟩
    rintro (_|j) hj
    · rfl
    · exact b _ (by omega)

def full (p : Market.Page) (alphabet : List ℕ) (n : ℕ) :=
  (words alphabet n).all fun xs =>
    let u j := xs.getD j 0
    !admiss n u || scans p n u

theorem pick (a : Actual A) (i : Point) {p : Market.Page} {alphabet : List ℕ}
    (inside : ∀ j, color A j∈alphabet) (good : full p alphabet (deg A i)=true) : Pick p A i := by
  obtain ⟨v,w⟩ := wheel_exists a.ready i
  obtain ⟨ys,g,h⟩ := listCover (fun j => color A (v j)) alphabet (deg A i) (fun _ _ => inside _)
  have e := List.all_eq_true.mp good _ g
  have b := allowed a w (fun j => ys.getD j 0) h
  simp only [b,Bool.not_true,Bool.false_or] at e
  exact selected w p h e
