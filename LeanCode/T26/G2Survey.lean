module
public import T26.G2Rim
@[expose] public section
noncomputable section
namespace G16.Bridge
open T26 T26.Words T26.Face T26.CaseGeometry T26.Assembly T26.Rims T26.Census
open Production Finset X3.Direction
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000
open _root_.Speed
structure Card where
  mid : ℕ
  l : ℕ
  bits : ℕ

namespace Card
variable (c : Card)
def n := c.mid+4
def item (h : ℕ) := field c.bits 4 (h % c.n)
structure Has (A : Faceted Y) (i : T26.Label) (v : ℕ → T26.Label) (r : Bool) : Prop where
  tour : Tour A i v r
  wrap : ∀ t, v (t%deg A i) = v t
  mid : c.mid = color A i
  count : c.n = deg A i
  color : ∀ t, c.item t = Census.color A (v t)

end Card
namespace Card
variable {Y : Config} {A : Faceted Y} {i j k : T26.Label} {v : ℕ → T26.Label}
    {r : Bool} (c : Card)
def prev (t : ℕ) := c.item (t+c.n-1)
def line (h : Hue) (t : ℕ) :=
  h.live c.mid (c.item t) (c.item (t+1)) c.l &&
  h.live c.mid (c.item (t+1)) (c.item t) c.l

def total (g : ℕ → ℕ) : ℕ → ℕ
| 0 => 0
| n+1 => total g n + g n
theorem totalEq (g : ℕ → ℕ) (n : ℕ) : total g n = ∑ t ∈ range n, g t := by
  induction n <;> simp only [total, *,sum_range_succ,sum_range_zero]

def sumZ (f : ℕ → ℤ) : ℕ → ℤ
| 0 => 0
| n+1 => sumZ f n + f n
theorem sumZ_eq (f : ℕ → ℤ) (n : ℕ) : sumZ f n = ∑ t ∈ range n, f t := by
  induction n <;> simp only [sumZ, *,sum_range_succ,sum_range_zero]
def pay (h : Hue) (t : ℕ) : ℤ :=
  h.cost c.l (c.item t) (c.item (t+1)) +
  h.debit c.mid (c.item t) (c.prev t) (c.item (t+1))
def check (h : Hue) (q : Orbit.Wheel) :=
  Nat.blt c.mid h.size && Nat.blt c.l 25 &&
  Nat.beq (scale h.size c.mid (total c.item c.n) (total (mark ∘ c.item) c.n)) c.l &&
  (List.range c.n).all (c.line h) &&
  Nat.beq (q.n+2) c.n && decide (q.bare ≤ sumZ (c.pay h) c.n)

def Position (d : Scheme) (x : Orbit.Wheel) :=
  ∀ a, ∀ t<c.n, Bid d c.mid c.l (c.prev t) (c.item t) (c.item (t+1)) (c.item (t+2))
    (x.offer a t).val
structure Explains (d : Scheme) (x : Orbit.Wheel) : Prop where
  check : c.check d.h x = true
  positions : c.Position d x

variable {c} {d : Scheme} {x : Orbit.Wheel}
theorem survey (g : c.Has A i v r) (s : c.Explains d x) :
    color A i < d.h.size ∧ tint d.h.size A i = c.l ∧
    ∀ j k, A.atlas.Tri j i k →
      d.h.live (color A i) (color A j) (color A k) c.l = true ∧
      d.h.live (color A i) (color A k) (color A j) c.l = true := by
  have hc := s.check
  simp only [check,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,List.all_eq_true,List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨m,hl⟩,eq⟩,l⟩,_⟩,_⟩ := hc
  refine ⟨g.mid ▸ m,?_,?_⟩
  · rw [tint,Tour.nsum g.tour,Tour.nsum g.tour]
    simp only [totalEq,g.count,Function.comp_def,← g.color,← g.mid] at eq ⊢
    exact eq
  · intro j k tri
    obtain ⟨t,ht,rfl,rfl⟩ := Tour.locate g.tour tri
    have e := l t (g.count.symm ▸ ht)
    simp only [line,Bool.and_eq_true,g.color,g.mid] at e
    cases r
    · exact e
    · exact e.symm

theorem fitted (a : Actual A) (few : (eight A).card ≤ 1) (ds : d.Sound)
    (w : ∀ i, ∃ c v r x, Has c A i v r ∧ c.Explains d x) :
    d.Fitted A (tint d.h.size A) := by
  have small (i : T26.Label) : color A i < d.h.size := by
    obtain ⟨_,_,_,_,v,b⟩ := w i
    exact (survey v b).1
  refine ⟨a,few,ds,small,?_,?_⟩ <;> intro i j k tri <;>
    obtain ⟨c,_,_,_,v,b⟩ := w i <;>
    obtain ⟨_,eq,h⟩ := survey v b <;>
    have ok := b.check <;>
    simp only [check,Bool.and_eq_true,Nat.blt_eq] at ok <;>
    rw [eq] <;> refine ⟨small _,small _,small _,ok.1.1.1.1.2,?_⟩
  · exact (h _ _ tri).1
  · exact (h _ _ tri).2
end Card
end G16.Bridge
end
