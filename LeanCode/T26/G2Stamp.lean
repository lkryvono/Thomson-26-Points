module
public import T26.G2Survey
@[expose] public section
noncomputable section
namespace G16.Bridge
open T26 T26.Words T26.Face T26.CaseGeometry T26.Assembly T26.Rims T26.Census
open Production Finset X3.Direction
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option maxRecDepth 22000
namespace Card
variable {Y : Config} {A : Faceted Y} {i : T26.Label} {v u : ℕ → T26.Label}
    {r : Bool} {c : Card} {d : Scheme} {x : Orbit.Wheel}

theorem schedule (f : d.Fitted A (tint d.h.size A)) (T : Outer.Table)
    (g : c.Has A i v r) (s : c.Explains d x) :
    Order d.palette A ((d.args A (tint d.h.size A)).plan A T) i x v r := by
  let L := tint d.h.size A
  let P := (d.args A L).plan A T
  have b := s.check
  simp only [check,Bool.and_eq_true,Nat.beq_eq,decide_eq_true_eq] at b
  have len := b.1.2
  have l : L i = c.l := (survey g s).2.1
  have frame := Tour.frame f.actual.ready g.tour g.wrap
  refine ⟨g.count.symm.trans len.symm,?_,?_⟩
  · have total : ((sumZ (c.pay d.h) c.n : ℤ):ℝ) =
        ∑ y ∈ A.neighbors i, P.base i y := by
      rw [sumZ_eq,Int.cast_sum]
      simp only [Plan.base,sum_add_distrib,g.tour.faceSum (P.C i),g.tour.spokeSum (P.D i)]
      rw [← sum_add_distrib,g.count]
      refine sum_congr rfl fun h _ => ?_
      dsimp only [pay,prev]
      rw [←l,g.mid,g.count,g.color,g.color,g.color]
      exact f.base T (frame h)
    exact le_trans (Int.cast_le.mpr b.2) total.le
  · intro a h ht
    have e := s.positions a h (ht.trans_eq len)
    unfold prev at e
    rw [←l,g.mid,g.count,g.color,g.color,g.color,g.color] at e
    exact f.data T (frame h) e

open Orbit
structure Code where
  i : ℕ
  l : ℕ
  p : ℕ
  j : ℕ
  k : ℕ
  q : ℕ

def Code.eq (a b : Code) :=
  Nat.beq a.i b.i && Nat.beq a.l b.l && Nat.beq a.p b.p &&
  Nat.beq a.j b.j && Nat.beq a.k b.k && Nat.beq a.q b.q

theorem Code.same {a b : Code} (h : a.eq b = true) : a = b := by
  cases a; cases b
  simp only [eq,Bool.and_eq_true,Nat.beq_eq] at h
  simp only [mk.injEq]
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

def code (c : Card) (j : ℕ) :=
  Code.mk c.mid c.l (c.prev j) (c.item j) (c.item (j+1)) (c.item (j+2))

def Code.bid (e : Code) (d : Scheme) (t : Ticket) :=
  Bid d e.i e.l e.p e.j e.k e.q t.val

structure Stamp (d : Scheme) where
  tag : Code
  t : Ticket
  proof : tag.bid d t

structure Track (d : Scheme) where
  tag : ℕ → Code
  select : ℕ → Ticket
  ok : ∀ i, (tag i).bid d (select i)

variable {d : Scheme}
def atom (x : Stamp d) : Track d :=
  ⟨fun _ => x.tag,fun _ => x.t,fun _ => x.proof⟩
def branch (m : ℕ) (u v : Track d) : Track d :=
  ⟨fun i => bif Nat.blt i m then u.tag i else v.tag i,
   fun i => bif Nat.blt i m then u.select i else v.select i,by
     intro i;cases Nat.blt i m;exact v.ok i;exact u.ok i⟩

structure Program (d : Scheme) where
  select : ℕ → ℕ → Ticket
  test : Card → Bool
  ok : ∀ c, test c = true → ∀ a i, i<c.n → (c.code i).bid d (select a i)
def arm (x : Track d) : Program d :=
  ⟨fun _ => x.select, fun c => T26.Lanes.every (fun i => (c.code i).eq (x.tag i)) c.n, by
    intro c b a i h
    have e := Code.same (Lanes.all_true b i h)
    rw [e];exact x.ok i⟩
def node (m : ℕ) (u v : Program d) : Program d :=
  ⟨fun z i => bif Nat.blt z m then u.select z i else v.select z i,
    fun c => u.test c && v.test c,by
      intro c b a i h
      rw [Bool.and_eq_true] at b
      cases Nat.blt a m
      · exact v.ok c b.2 a i h
      · exact u.ok c b.1 a i h⟩
