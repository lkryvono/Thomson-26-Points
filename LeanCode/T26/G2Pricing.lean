module
public import T26.G2Orient
public import T26.QuickFaces
@[expose] public section
noncomputable section
namespace X3.Registry
open T26 T26.Search.Surface T26.Search.Packed Star T26.Assembly T26.Census T26.Search T26.CaseGeometry T26.Market T26.Rims G16 G16.Bridge
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def Range (p : ℕ → Bool) (a b : ℕ) := ∀ j, a≤j → j<b → p j=true
theorem test (p : ℕ → Bool) (a n : ℕ)
    (ok : T26.Lanes.every (fun i => p (a+i)) n=true) : Range p a (a+n) := by
  intro j l u
  have e := T26.Lanes.all_true ok (j-a) (by omega)
  rwa [Nat.add_sub_of_le l] at e
theorem merge {p a b} (m : ℕ) (u : Range p a m) (v : Range p m b) : Range p a b := by
  intro j l r
  rcases Nat.lt_or_ge j m with h|h
  · exact u _ l h
  · exact v _ h r

/-- Only the inverse addresses depend on the direction and starting spoke. -/
def inverse (f back : Data) (j : ℕ) :=
  let w := f j
  (T26.Lanes.every (fun k => Nat.beq (copies w k) (countAt (h w) (item w) k)) 5) &&
  (!enabled w || (T26.Lanes.every (fun k =>
    Nat.beq (back (word (h w) k false (item w))) (j+1) &&
    Nat.beq (back (word (h w) k true (item w))) (j+1)) (h w)))
def amt (v l : ℕ) := if l=2 then Page.read v 48 48 else Page.read v 0 48
def height (v : ℕ) := Page.read v 96 4
def near (v : ℕ) := Page.read v 100 4
def page (w v l : ℕ) : Page :=
  ⟨Nat.land w (2^84-1) + 2^132 * amt v l,1⟩
def plans (d : Market.Plan) (l : ℕ) : Market.Plan :=
  if l=2 then {d with shift:=fun _ => 0,plain:=true,b:=d.l} else d
def agrees (t : Tables26) (d : Market.Plan) (w v l : ℕ) :=
  let p := page w v l
  p.check (plans d l) && Nat.beq (p.fee 0) (amt v l) &&
  Nat.beq (p.h 0) (h w) && decide (p.score 0 = price w) &&
  T26.Lanes.every (fun k => Nat.beq (p.u 0 k) (item w k)) (h w)
def fitsClass (d : Market.Plan) (w : ℕ) :=
  T26.Lanes.every (fun k => decide (copies w k ≤ d.counts k)) d.patch.K
def audit (f pay : Data) (d : Market.Plan) (t : Tables26) (live : Bool) (j : ℕ) :=
  let w := f j
  let v := pay j
  !fitsClass d w ||
  (enabled w && Nat.beq (height v) (h w) && agrees t d w v 0 &&
    (!live || (agrees t d w v 2 && Nat.beq (near v) (tally (h w) (center t) (item w)))))
def budget (t : Tables26) (v l r : ℕ) :=
  rate l (center t) (classCount t (center t)) (height v) r (near v) (factor l*amt v l)
def ceiling (t : Tables26) (back pay : Data) (x : ℕ) :=
  let u := back (x/12)
  let v := pay (u-1)
  bif Nat.beq u 0 || Nat.beq (height v) 0 then 18446744073709551615
  else budget t v (x%4) (x/4%3)
def Honors (b : P01Tariff.Book) (t : Tables26) (back pay : Data) :=
  ∀ l r h z, b.cost l r h z ≤ ceiling t back pay (12*z+4*r+l)
def verify (t : Tables26) (back pay cell : Data) (a : ℕ) :=
  let w := cell a
  let v := Nat.land (Nat.shiftRight w 32) 18446744073709551615
  Nat.beq v 0 || decide (v ≤ ceiling t back pay (Nat.land w 4294967295))
def quote (cell : Data) (a i : ℕ) :=
  let w := cell a
  bif Nat.beq (Nat.land w 4294967295) i then Nat.land (Nat.shiftRight w 32) 18446744073709551615 else 0
theorem honored {t back pay} {b : P01Tariff.Book} (cell : Data) (m : ℕ) (a : Data)
    (pos : 0<m)
    (repr : ∀ l r h z, b.cost l r h z=quote cell (a (12*z+4*r+l)%m) (12*z+4*r+l))
    (ok : Range (verify t back pay cell) 0 m) : Honors b t back pay := by
  intro l r h z
  rw [repr]
  generalize 12*z+4*r+l = x
  have v := ok _ (Nat.zero_le _) (Nat.mod_lt (a x) pos)
  simp only [verify,Bool.or_eq_true,Nat.beq_eq,decide_eq_true_eq] at v
  unfold quote
  dsimp only
  cases e : Nat.beq (Nat.land (cell (a x%m)) 4294967295) x
  · exact Nat.zero_le _
  · rw [Nat.beq_eq] at e
    rw [e] at v
    exact v.elim (fun h => h.trans_le (Nat.zero_le _)) id

theorem fallback {t back pay} {b : P01Tariff.Book} (h : ∀ a i j k, b.cost a i j k=0) :
    Honors b t back pay := fun _ _ _ _ => (h ..).trans_le (Nat.zero_le _)
