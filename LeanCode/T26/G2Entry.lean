module
public import T26.G2Stamp
public import T26.G2Select
@[expose] public section
noncomputable section
namespace X3.Registry
open T26 T26.Assembly T26.Census T26.CaseGeometry T26.Market T26.Rims G16 G16.Bridge G16.Bridge.Card Finset
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 22000
def h (w : ℕ) := Page.read w 0 4
def item (w j : ℕ) := Page.read w (4+4*j) 4
def price (w : ℕ) : ℤ := (Page.read w 36 48:ℤ) - 2^46
def copies (w k : ℕ) := Page.read w (84+4*k) 4
def enabled (w : ℕ) := Nat.testBit w 104
def countAt (n : ℕ) (u : ℕ → ℕ) (k : ℕ) :=
  Census.one k (n-4) + Card.total (fun j => Census.one k (u j)) n
def fits (w : ℕ) (c : Card) (s : ℕ) :=
  Nat.beq c.n (h w) &&
  (List.range c.n).all fun j => Nat.beq (c.item j) (item w ((s+j)%c.n))
def Served (d : Scheme) (w : ℕ) :=
  enabled w = true → ∃ (q : Orbit.Wheel) (c : Card) (s : ℕ),
    price w=q.score ∧ q.Valid ∧ c.Explains d q ∧ fits w c s=true
theorem attest {d : Scheme} (q : Orbit.Wheel) (c : Card) (s : ℕ) (g : Program d) (w : ℕ)
    (a : q.Valid) (e : g.select=q.offer)
    (ok : (decide (price w=q.score) && c.check d.h q && g.test c && fits w c s)=true) :
    Served d w := by
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  refine fun _ => ⟨q,c,s,ok.1.1.1,a,⟨ok.1.1.2,?_⟩,ok.2⟩
  intro b i hi
  rw [←e]
  exact g.ok _ ok.1.2 b i hi
abbrev Data := ℕ → ℕ
def Unit (d : Scheme) (f : Data) (a b : ℕ) := ∀ j, a ≤ j → j < b → Served d (f j)
theorem join {d f a b} (m : ℕ) (x : Unit d f a m) (y : Unit d f m b) : Unit d f a b := by
  intro j l r
  rcases Nat.lt_or_ge j m with h|h
  · exact x _ l h
  · exact y _ h r
theorem one {d f} (j : ℕ) (x : Served d (f j)) : Unit d f j (j+1) :=
  fun i a b => by rw [show i=j by omega];exact x
theorem off {d f a b} (p : (List.range (b-a)).all (fun i => !(enabled (f (a+i))))=true) : Unit d f a b := by
  intro j l u e
  have v := List.all_eq_true.mp p (j-a) (List.mem_range.mpr (by omega))
  simp [Nat.add_sub_of_le l,e] at v

variable {Y : Config} {A : Faceted Y} {i : T26.Label} {v : ℕ → T26.Label}
theorem sumv (w : X3.Spin A i v) {M : Type} [AddCommMonoid M] (f : T26.Label → M) :
    ∑ y ∈ A.neighbors i, f y = ∑ n ∈ range (deg A i), f (v n) := by
  conv_lhs => rw [← w.entire]
  exact sum_image w.inj
theorem spinShift (w : X3.Spin A i v) (d : ℕ) : X3.Spin A i (fun j => v (d+j)) := by
  induction d with
  | zero => simpa
  | succ d ih =>
    let w' := fun j => v (d+j)
    have sh : (fun j => v (d+1+j))=(fun j => w' (j+1)) := by
      funext j;dsimp [w'];congr 1;omega
    rw [sh]
    have step := ih.wrap
    change ∀ x, w' (x%deg A i) = w' x at step
    have pos : 0<deg A i := card_pos.mpr ⟨_,(A.neighbor_iff ..).mpr (w.edge 0)⟩
    have inj : Set.InjOn (fun j => w' (j+1)) ↑(range (deg A i)) := by
      intro x hx y hy e
      have m : (x+1)%deg A i=(y+1)%deg A i :=
        ih.inj (mem_range.mpr (Nat.mod_lt _ pos)) (mem_range.mpr (Nat.mod_lt _ pos))
          ((step _).trans (e.trans (step _).symm))
      exact (Nat.ModEq.add_right_cancel' 1 (show Nat.ModEq (deg A i) (x+1) (y+1) from m)).eq_of_lt_of_lt
        (mem_range.mp hx) (mem_range.mp hy)
    refine ⟨fun j => ih.edge (j+1),?_,inj,?_,?_⟩
    · intro t
      exact (step _).symm.trans ((congrArg w' (Nat.mod_add_mod t _ 1)).trans (step _))
    · apply eq_of_subset_of_card_le
      · intro x ex
        obtain ⟨j,_,rfl⟩ := mem_image.mp ex
        exact (A.neighbor_iff ..).mpr (ih.edge (j+1))
      rw [card_image_of_injOn inj,card_range];exact le_rfl
    · rcases ih.turns with fw|rv
      · exact Or.inl (fun j => fw (j+1))
      · exact Or.inr (fun j => rv (j+1))
theorem tour (w : Spin A i v) : ∃ r, Direction.Tour A i v r := by
  have wrap : v (deg A i) = v 0 := by simpa using (w.wrap (deg A i)).symm
  rcases w.turns with fw|rv
  · exact ⟨false,w.edge,fun j => (fw j).1,wrap,sumv w,sumv w⟩
  refine ⟨true,w.edge,fun j => (rv j).2,wrap,sumv w,?_⟩
  intro f
  rw [sumv w]
  have e := sum_range_succ' (fun j => f (v j)) (deg A i)
  rw [sum_range_succ,wrap] at e
  exact add_right_cancel e

def HasWord (A : Faceted Y) (i : Point) (w : ℕ) :=
  h w=deg A i ∧ ∃ v, Spin A i v ∧ ∀ j<h w, item w j=color A (v j)
theorem play {c : Card} {w s : ℕ} (a : HasWord A i w) (b : fits w c s=true) :
    ∃ v r, c.Has A i v r := by
  obtain ⟨n,v,t,p⟩ := a
  simp only [fits,Bool.and_eq_true,List.all_eq_true,List.mem_range,Nat.beq_eq] at b
  have u := spinShift t s
  obtain ⟨r,o⟩ := tour u
  have hn := b.1.trans n
  refine ⟨_,r,o,u.wrap,?_,hn,?_⟩
  · rw [color,←hn,Card.n];omega
  intro j
  have eq := b.2 (j%c.n) (Nat.mod_lt j (by unfold Card.n;omega))
  rw [show c.item (j%c.n)=c.item j by simp [Card.item],Nat.add_mod_mod] at eq
  have ej := p ((s+j)%c.n) (by rw [←b.1];apply Nat.mod_lt;unfold Card.n;omega)
  rw [hn,t.wrap] at ej
  rw [hn] at eq
  exact eq.trans ej
