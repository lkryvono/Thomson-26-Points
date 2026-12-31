module
public import T26.SingleNeed
public import T26.ClassEnd
@[expose] public section
open Finset T26 T26.Assembly T26.CaseGeometry T26.Search T26.Search.Surface T26.Search.Packed Star
namespace X3
noncomputable section
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
abbrev Point := T26.Label
def loc (M : Hull27.Atlas) (seed i : Point) :=
  if i=seed then 0 else if M.edge i seed then 1 else 2
def ring (M : Hull27.Atlas) (i : Point) (v : ℕ → Point) :=
  let n := (M.nbr i).card
  (∀ j, j<n → M.edge i (v j)) ∧ Set.InjOn v ↑(range n) ∧
  ∃ f : Bool, ∀ j, j<n →
    (if f then M.turn i (v j) else M.turn (v j) i) = v ((j+1)%n)
variable {M : Hull27.Atlas} {seed : Point} {σ : Chart} {t : Tables26} {u : ℕ → Point}
theorem rings (g : Ground M t) {i : ℕ} {a : ℕ → ℕ} (h : Cyclic (g.target σ) i a) :
    ring M (pt σ i) (pt σ ∘ a) := by
  obtain ⟨p,f,q⟩ := h
  have adj (j) (hj : j<(g.target σ).deg i) : (g.target σ).adj i (a j) :=
    (p.rim _ (p.bound _ hj)).mpr ⟨j,hj,rfl⟩
  refine ⟨fun j hj => (adj j hj).2.2,?_,f,?_⟩
  · intro j hj k hk eq
    have x := mem_range.mp hj
    have y := mem_range.mp hk
    have e := pt_inj (adj j x).2.1 (adj k y).2.1 eq
    rcases lt_trichotomy j k with b|b|b
    · exact (p.distinct _ _ b y e).elim
    · exact b
    · exact (p.distinct _ _ b x e.symm).elim
  · intro j hj
    have e := congrArg (pt σ) (q j hj)
    cases f <;> simpa only [around,Ground.target,Bool.false_eq_true,if_false,if_true,
      Function.comp_apply,pt_nm] using e

def charge (M : Hull27.Atlas) (t : Tables26) (s : Point → ℕ → ℕ)
    (seed : Point) (l : ℕ) (i : Point) :=
  if l=0 then weighted M (center t) (fun v => s v 0) seed i else s i l
structure Dominates (b : P01Tariff.Book) (M : Hull27.Atlas) (t : Tables26)
    (s : Point → ℕ → ℕ) : Prop where
  positive : ∀ l, l<4 → 0<b.B l
  total : ∀ l, l<4 → (∑ i, s i l) ≤ b.B l
  cyclic : ∀ w, (M.nbr w).card = center t → ∀ i v, ring M i v → ∀ l, l<4 →
    b.cost l (loc M w i) (M.nbr i).card
      (numeral (fun j => (M.nbr (v j)).card-3) (M.nbr i).card) ≤ charge M t s w l i
variable {s : Point → ℕ → ℕ} {b : P01Tariff.Book}
theorem remap (q : Numbered M seed (center t) σ u) (g : Ground M t)
    (fav : Favorable M (center t) (fun v => s v 0) seed) (a : Dominates b M t s)
    (l : ℕ) (hl : l<4) :
    b.full t (g.target σ) 26 (charge M t s seed l ∘ pt σ) l ∧
    (∑ i ∈ range 26, charge M t s seed l (pt σ i)) ≤ b.B l := by
  constructor
  · intro i hi v hv
    rw [q.site g hi]
    exact a.cyclic seed fav.1 _ _ (rings g hv) l hl
  have eq : (∑ i ∈ range 26, charge M t s seed l (pt σ i)) = ∑ i, charge M t s seed l i := by
    refine sum_nbij' (pt σ) (nm σ) (fun _ _ => mem_univ _) (fun i _ => mem_range.mpr (numLt σ i))
      (fun _ hj => nm_pt σ (mem_range.mp hj)) (fun _ _ => pt_nm σ _) (fun _ _ => rfl)
  rw [eq]
  by_cases z : l=0
  · subst l; exact fav.2.trans (a.total _ hl)
  · simpa only [charge,if_neg z] using a.total _ hl
theorem stars (q : Numbered M seed (center t) σ u) (g : Ground M t)
    (fav : Favorable M (center t) (fun v => s v 0) seed) (a : Dominates b M t s)
    {o : Pilot.Offer} (checked : b.check (Pilot.size o.nstars) (Pilot.data o.stars)=true) :
    Star.PriceOK t (g.target σ) (Pilot.size o.nstars) (Pilot.data o.stars) := by
  apply P01Tariff.Book.settle (N:=26) (T:=g.target σ) checked (fun _ _ h => h.1)
  exact fun l hl => ⟨a.positive l hl,_,remap q g fav a l hl⟩
end
end X3
