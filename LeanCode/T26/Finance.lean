module
public import T26.Cyclic26
@[expose] public section
open Finset T26 T26.Assembly T26.Census T26.CaseGeometry T26.Search T26.Search.Surface T26.Search.Packed Star
namespace X3
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {Y : Config} {A : Faceted Y} {i : Point} {M : Hull27.Atlas} {v u : ℕ → Point}
def tally (h n : ℕ) (u : ℕ → ℕ) := ((range h).filter (fun j => u j+4=n)).card
theorem neighbours (a : Actual A) (w : Spin A i v) (n : ℕ) {b : ℕ → ℕ}
    (digits : ∀ j<deg A i, b j=color A (v j)) :
    (nearby A.atlas n i).card = tally (deg A i) n b := by
  let s := (range (deg A i)).filter (fun j => b j+4=n)
  have f (j) (h : j<deg A i) : b j+4=(A.atlas.nbr (v j)).card := by
    rw [digits _ h,A.nbr_eq]
    exact Nat.sub_add_cancel (a.ready.four _)
  have e : nearby A.atlas n i=s.image v := by
    ext x
    simp only [nearby,origins,mem_filter,mem_univ,true_and,mem_image,s,mem_range]
    constructor
    · rintro ⟨e,h⟩
      have u := (A.neighbor_iff i x).mpr h
      rw [← w.entire] at u
      obtain ⟨j,k,rfl⟩ := mem_image.mp u
      exact ⟨j,⟨mem_range.mp k,(f _ (mem_range.mp k)).trans e⟩,rfl⟩
    · rintro ⟨j,⟨h,e⟩,rfl⟩
      exact ⟨(f _ h).symm.trans e,w.edge _⟩
  rw [e,card_image_of_injOn (w.inj.mono (show (↑s : Set ℕ) ⊆ ↑(range (deg A i)) from
    fun _ hj => (mem_filter.mp hj).1))]
  rfl
def rate (l n copies h r k pay : ℕ) : ℕ :=
  if l=0 then
    if r=0 then copies*pay else if h=n then 0 else
    if r=1 then copies*pay/k else if k=0 then pay else 0
  else pay
def word (h k : ℕ) (f : Bool) (x : ℕ → ℕ) :=
  numeral (fun j => x (step h k f j)+1) h
structure Funds (A : Faceted Y) where
  lanes : ℕ → Lane A
  scale : ℕ → ℕ
namespace Funds
def due (d : Funds A) (i : Point) (l : ℕ) := d.scale l*(d.lanes l).fee i
def cover (d : Funds A) (t : Tables26) (b : P01Tariff.Book) :=
  ∀ l, l<4 → 0<b.B l ∧ (d.scale l:ℤ)*(d.lanes l).p.b ≤ b.B l ∧
  ∀ i, let q := (d.lanes l).rows i
       let h := q.page.h q.j
       let x := q.page.u q.j
       ∀ k<h, ∀ f, ∀ r<3, b.cost l r h (word h k f x) ≤
         rate l (center t) (classCount t (center t)) h r (tally h (center t) x) (d.due i l)
variable {t : Tables26} {b : P01Tariff.Book} {d : Funds A}
theorem dominates (a : Actual A) (c : d.cover t b) (eq : classOf A.atlas=t) (o : Run.Orient A M) :
    Dominates b M t d.due := by
  refine ⟨fun l hl => (c _ hl).1,?_,?_⟩
  · intro l hl
    have q := (mul_le_mul_of_nonneg_left ((d.lanes l).total a) (Int.natCast_nonneg (d.scale l))).trans (c _ hl).2.1
    unfold due
    rw [← mul_sum]
    exact_mod_cast q
  intro w _ i u r l hl
  have rot := turn o r
  let q := (d.lanes l).rows i
  obtain ⟨v,od,signs⟩ := q.word
  obtain ⟨k,hk,f,e⟩ := cyclic a od rot
  rw [q.h] at signs
  have hh : ∀ j<deg A i, (M.nbr (u j)).card-3 = q.page.u q.j (step (deg A i) k f j)+1 := by
    intro j hj
    have z : 0<deg A i := by omega
    have h : step (deg A i) k f j < deg A i := Nat.mod_lt _ z
    rw [ids o, e _ hj, signs _ h]
    unfold color
    have := a.ready.four (v (step (deg A i) k f j))
    unfold deg at *
    omega
  have m : loc M w i<3 := by unfold loc;split_ifs <;> decide
  have test := (c _ hl).2.2 i
  change ∀ k<q.page.h q.j, _ at test
  rw [q.h] at test
  have lkup := test k hk f _ m
  rw [ids o,digits hh]
  refine lkup.trans (le_of_eq ?_)
  rw [← neighbours a od (center t) signs]
  have span : 4≤center t ∧ center t≤8 := by unfold center;split_ifs <;> decide
  have z := classExact A.atlas (center t) span.1 span.2
  rw [eq] at z
  rw [← z, ← ids o i]
  have ct : count A.atlas (center t)=count M (center t) := by rcases o with rfl|rfl <;> rfl
  have nr : nearby A.atlas (center t) i=nearby M (center t) i := by rcases o with rfl|rfl <;> rfl
  rw [ct,nr]
  by_cases z : l=0
  · subst l
    by_cases h : i=w
    · simp [charge,rate,loc,weighted,h]
    by_cases e : M.edge i w <;> simp [charge,rate,loc,weighted,h,e]
  · simp [charge,rate,z]
end Funds
end
end X3
