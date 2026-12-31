module
public import T26.Contracts26
meta import T26Reader
@[expose] public section
open Finset T26.Search
namespace T26.Gauge
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
readBook16 "Gauge26.bin"
def B (i : ℕ) : ℤ := [11704990621, 12230808774, 12409476826, 12612564231, 12697498787, 12828184674].getD i 0
def G (i : ℕ) : ℤ := [-19243804252, -6775657607, 5712727263, 18325291494, 30889362645].getD i 0
def Q (i : ℕ) : ℤ := [-66654276324, -68167039348, -68823041737, -69962658123, -70619987773, -71736114747].getD i 0
def add : ℤ := -1092986520
def shift : ℤ := 3903716000
def stride : ℕ := 72523
noncomputable def cap (x y z : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight Common16Gauge26 (24*(z*(z+1)*(z+2)/6+y*(y+1)/2+x))) 16777215
noncomputable def pay (a : ℕ) : ℕ := cap (a%64) (a/64%64) (a/4096)
def corner (a : ℕ) := if a=6 then [2,3] else [a]
def options (x : ℕ) := if x=49 then [14,21] else
  (corner (x/7)).flatMap fun a => (corner (x%7)).map fun b => a*6+b
noncomputable def pos (a b c : ℕ) := 8436-(36-a)*(37-a)*(38-a)/6+
   ((36-a)*(37-a)-(36-b)*(37-b))/2+c-b
noncomputable def raw (i j k : ℕ) :=
  let a := min i (min j k)
  let c := max i (max j k)
  let b := i+j+k-a-c
  (Nat.land (Nat.shiftRight Common16Gauge26Raw (96*pos a b c)) (2^48-1):ℤ)
def bound (x y z a b c : ℕ) :=
  2000*((cap x y z:ℤ)-stride) + B (a/6)+B (b/6)+B (c/6) ≤ raw a b c + add
noncomputable def sheet (z : ℕ) := (List.range (z+1)).all fun y => (List.range (y+1)).all fun x =>
  (options x).all fun a => (options y).all fun b => (options z).all fun c =>
    decide (2000*((cap x y z:ℤ)-stride) + B (a/6)+B (b/6)+B (c/6) ≤ raw a b c + add)
theorem safe {z : ℕ} (h : sheet z = true) {x y a b c : ℕ} (xy : x≤y) (yz : y≤z)
    (hi : a∈options x) (hj : b∈options y) (hk : c∈options z) : bound x y z a b c := by
  simp only [sheet,List.all_eq_true,List.mem_range,decide_eq_true_eq] at h
  exact h y (by omega) x (by omega) a hi b hj c hk

namespace Single
open T26.Search T26.Search.Packed.Wild
def root (t : Tables26) := ∑ g ∈ range 5, (T26.Search.classCount t (g+4):ℤ)*(shift-G g)
def rate (r : Rates) := (List.range 5).all fun g => (List.range 6).all fun i =>
  decide (2000*(price r g i : ℤ)-shift+G g ≤ ((g:ℤ)+4)*B i + Q i)
def fits (t : Tables26) (r : Rates) :=
  decide (root t ≤ 2000*(r.base:ℤ)) && r.stride == stride && rate r
noncomputable def seen (z n : ℕ) := (List.range n).all fun j => Nat.ble (fee (line z j)) (pay (rawKey (line z j)))
theorem known {z n : ℕ} (h : seen z n = true) {q f : ℕ} (p : printed z n q f) : f ≤ pay q := by
  obtain ⟨i,u,rfl,rfl⟩ := p
  exact Nat.ble_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr u))
def Geometry (t : Tables26) (T : Target) (r : Rates) :=
  ∀ total ks, admissible t T r total ks → ks.length ≤ 58 →
    ∃ (vertex face : ℤ), vertex+face ≤ 0 ∧
     2000*(total:ℤ) ≤ root t + vertex ∧
     2000*((ks.map pay).sum:ℤ) ≤ face + 2000*stride*(ks.length:ℤ)
theorem charge {t : Tables26} {T : Target} {r : Rates} {z n : ℕ}
    (a : fits t r = true) (b : seen z n = true) (g : Geometry t T r) :
    TableOK t T r z n := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  refine T26.Contracts.Faces.ok ⟨pay,fun _ _ h => known b h,?_⟩
  intro t0 ks h k
  obtain ⟨u,v,x,y,w⟩ := g _ _ h k
  rw [a.1.2]
  have z : (t0:ℤ)+(ks.map pay).sum ≤ r.base + (stride:ℤ)*ks.length := by
    linarith only [x,y,w,a.1.1]
  exact_mod_cast z
def idle (r : Rates) := (List.range 35).all fun k => price r (k/7) (k%7) == 0
theorem blank {t : Tables26} {T : Target} {r : Rates} {z n : ℕ}
    (a : idle r = true) (b : n = 0) : TableOK t T r z n := by
  intro total bill h _ use
  cases bill with
  | cons v l =>
    obtain ⟨i,u,_⟩ := use v (by simp)
    omega
  | nil =>
    obtain ⟨l,m,_,_,_,_,e,_⟩ := h
    simp only [idle,List.all_eq_true,List.mem_range,beq_iff_eq] at a
    have q : ∀ k, k ≤ 35 →
        accumulate (fun j => units t l m (j/7) (j%7)*price r (j/7) (j%7)) k = 0 := by
      intro k
      induction k with
      | zero => intro; rfl
      | succ k ih =>
        intro h
        rw [accumulate,ih (by omega),a k (by omega),mul_zero,add_zero]
    rw [e,correction,q 35 le_rfl]
    simp
def Need (t : Tables26) (T : Target) (r : Rates) (n : ℕ) :=
  n≠0 ∨ idle r ≠ true → Geometry t T r
theorem checked {t : Tables26} {T : Target} {r : Rates} {z n : ℕ}
    (a : fits t r = true ∨ (idle r = true ∧ n=0)) (b : seen z n = true) (g : Need t T r n) :
    TableOK t T r z n := by
  by_cases u : idle r = true ∧ n=0
  · exact blank u.1 u.2
  apply charge (a.resolve_right u) b
  apply g
  by_cases p : n=0
  · exact Or.inr fun e => u ⟨e,p⟩
  · exact Or.inl p
end Single

namespace Double
open T26.Twin.Search T26.Twin.Search.Packed.Wild
def root (t : Tables26) := ∑ g ∈ range 5, (T26.Twin.Search.classCount t (g+4):ℤ)*(shift-G g)
def rate (r : Rates) := (List.range 5).all fun g => (List.range 6).all fun i =>
  decide (2000*(price r g i : ℤ)-shift+G g ≤ ((g:ℤ)+4)*B i + Q i)
def fits (t : Tables26) (r : Rates) :=
  decide (root t ≤ 2000*(r.base:ℤ)) && r.stride == stride && rate r
noncomputable def seen (z n : ℕ) := (List.range n).all fun j => Nat.ble (fee (line z j)) (pay (rawKey (line z j)))
theorem known {z n : ℕ} (h : seen z n = true) {q f : ℕ} (p : printed z n q f) : f ≤ pay q := by
  obtain ⟨i,u,rfl,rfl⟩ := p
  exact Nat.ble_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr u))
def Geometry (t : Tables26) (T : Target) (r : Rates) :=
  ∀ total ks, admissible t T r total ks → ks.length ≤ 58 →
    ∃ (vertex face : ℤ), vertex+face ≤ 0 ∧
     2000*(total:ℤ) ≤ root t + vertex ∧
     2000*((ks.map pay).sum:ℤ) ≤ face + 2000*stride*(ks.length:ℤ)
theorem charge {t : Tables26} {T : Target} {r : Rates} {z n : ℕ}
    (a : fits t r = true) (b : seen z n = true) (g : Geometry t T r) :
    TableOK t T r z n := by
  simp only [fits,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  refine T26.Contracts.Faces.ok ⟨pay,fun _ _ h => known b h,?_⟩
  intro t0 ks h k
  obtain ⟨u,v,x,y,w⟩ := g _ _ h k
  rw [a.1.2]
  have z : (t0:ℤ)+(ks.map pay).sum ≤ r.base + (stride:ℤ)*ks.length := by
    linarith only [x,y,w,a.1.1]
  exact_mod_cast z
def idle (r : Rates) := (List.range 35).all fun k => price r (k/7) (k%7) == 0
theorem blank {t : Tables26} {T : Target} {r : Rates} {z n : ℕ}
    (a : idle r = true) (b : n = 0) : TableOK t T r z n := by
  intro total bill h _ use
  cases bill with
  | cons v l =>
    obtain ⟨i,u,_⟩ := use v (by simp)
    omega
  | nil =>
    obtain ⟨l,m,_,_,_,_,e,_⟩ := h
    simp only [idle,List.all_eq_true,List.mem_range,beq_iff_eq] at a
    have q : ∀ k, k ≤ 35 →
        accumulate (fun j => units t l m (j/7) (j%7)*price r (j/7) (j%7)) k = 0 := by
      intro k
      induction k with
      | zero => intro; rfl
      | succ k ih =>
        intro h
        rw [accumulate,ih (by omega),a k (by omega),mul_zero,add_zero]
    rw [e,correction,q 35 le_rfl]
    simp
def Need (t : Tables26) (T : Target) (r : Rates) (n : ℕ) :=
  n≠0 ∨ idle r ≠ true → Geometry t T r
theorem checked {t : Tables26} {T : Target} {r : Rates} {z n : ℕ}
    (a : fits t r = true ∨ (idle r = true ∧ n=0)) (b : seen z n = true) (g : Need t T r n) :
    TableOK t T r z n := by
  by_cases u : idle r = true ∧ n=0
  · exact blank u.1 u.2
  apply charge (a.resolve_right u) b
  apply g
  by_cases p : n=0
  · exact Or.inr fun e => u ⟨e,p⟩
  · exact Or.inl p
end Double
end
end T26.Gauge
