module
public import T26.Scan26.Roots
@[expose] public section
noncomputable section
open T26.Search T26.Twin.Search T26.Twin.Search.Packed
namespace T26.Twin.Search.Packed.Pilot.Batch.Bare
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000

abbrev CardRef := Nat × Nat
abbrev Address := Nat × Nat

def lower (x : Nat) := x &&& (2^1120-1)
def takeCol (n x i j : Nat) :=
  (((x >>> (1280+(32*n*(j-35)+32*i))) &&& (2^32-1)) <<< (32*j))

def direct (n x i : Nat) :=
  lower x ||| takeCol n x i 35 ||| takeCol n x i 36 |||
  takeCol n x i 37 ||| takeCol n x i 38 ||| (((x >>> 1248) &&& (2^32-1)) <<< 1248)

theorem low (x : Nat) :
    Relay.collect (fun j => x >>> (32*j)) 35 = lower x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [lower,Nat.testBit_and,Nat.testBit_two_pow_sub_one]
  by_cases h : i<1120
  · have a := Relay.collectRead (fun j => x >>> (32*j)) 35 (i/32) (i%32) (by omega) (by omega)
    rw [show 32*(i/32)+i%32=i by omega,Nat.testBit_shiftRight] at a
    rw [a,show 32*(i/32)+i%32=i by omega,decide_eq_true h,Bool.and_true]
  · rw [Relay.collectHigh _ _ _ (by omega),decide_eq_false h,Bool.and_false]

theorem same (n x i : Nat) : selectHeader n x i = direct n x i := by
  let g := fun j => if 35≤j ∧ j<39 then x >>> (1280+(32*n*(j-35)+32*i)) else x >>> (32*j)
  have aux (k : Nat) (hk : k≤35) :
      Relay.collect g k = Relay.collect (fun j => x >>> (32*j)) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change Relay.collect g k ||| ((g k &&& 4294967295) <<< (32*k)) =
        Relay.collect _ k ||| ((x >>> (32*k) &&& 4294967295) <<< (32*k))
      rw [ih (by omega), show g k=x >>> (32*k) by unfold g;rw [if_neg (by omega)]]
  change Relay.collect g 35 ||| takeCol n x i 35 ||| takeCol n x i 36 |||
    takeCol n x i 37 ||| takeCol n x i 38 ||| (((x >>> 1248) &&& (2^32-1)) <<< 1248) = _
  rw [aux 35 (by decide),low]
  rfl

def pick (f : CardRef) (i : Nat) : Option Nat :=
  if f.1=0 then some f.2 else if i<f.1 then some (direct f.1 f.2 i) else none

def fetch (bank : List CardRef) (a : Address) :=
  match bank[a.1]? with
  | none => none
  | some f => pick f a.2

def Secure (t : Tables26) (Ω : Family) (f : CardRef) :=
  ∀ i x, pick f i=some x → Refuted t Ω x

theorem single {t : Tables26} {Ω : Family} {x : Nat} (h : Refuted t Ω x) :
    Secure t Ω (0,x) := by
  intro i y k
  change some x=some y at k
  exact Option.some.inj k ▸ h

theorem fan {t : Tables26} {Ω : Family} {o : Offer} {n : Nat}
    (h : Many n t o) (hn : 0<n) (A : Atlas t Ω) (r : Turning t Ω)
    (a : Pilot.P13 t Ω o) (b : Pilot.P16 t Ω o) : Secure t Ω (n,o.root) := by
  intro i x k
  simp only [pick,Nat.ne_of_gt hn,if_false] at k
  split at k
  · rename_i hi
    have q := h A (fun T v p g => ⟨r T v p g,a T v p g,b T v p g⟩) i hi
    rw [selectRow,same,Option.some.inj k] at q
    exact q
  · contradiction

def Paid (deck : List CardRef) (l : List Nat) :=
  ∀ {t : Tables26} {Ω : Family}, (∀ f∈deck, Secure t Ω f) → ∀ x∈l, Refuted t Ω x

theorem byIndex {deck : List CardRef} {l : List Nat} (a : List Address)
    (h : a.map (fetch deck)=l.map some) : Paid deck l := by
  intro t Ω deny x hx
  have e : some x ∈ a.map (fetch deck) := h.symm ▸ List.mem_map_of_mem hx
  obtain ⟨b,_,h⟩ := List.mem_map.mp e
  unfold fetch at h
  split at h
  · contradiction
  · rename_i f eq
    exact deny f (List.mem_of_getElem? eq) _ _ h

theorem concat {deck : List CardRef} {l r : List Nat}
    (a : Paid deck l) (b : Paid deck r) : Paid deck (l++r) := by
  intro t Ω deny x hx
  exact (List.mem_append.mp hx).elim (a deny x) (b deny x)

def covers (deck : List CardRef) (d : Tables26) := Paid deck ((Prefix.start d 8).map Prod.snd)
theorem lift {d : Tables26} {l : List Nat} {deck : List CardRef}
    (w : Words d l) (v : Paid deck l) : covers deck d := by
  unfold covers
  rw [w]
  exact v

theorem close {t : Tables26} {deck : List CardRef} {b : Bills}
    (all : ∀ d∈bins t, covers deck d)
    (v : ∀ {Ω : Family}, Context t Ω [] → b.book (Pilot.P13 t Ω) → b.book (Pilot.P16 t Ω) →
      ∀ f∈deck, Secure t Ω f) : Result t 8 [] b := by
  intro Ω A r st fa _ _ w T z root _
  apply Classical.byContradiction
  intro no
  obtain ⟨hw,legal,fit,ok,h,p,e,g,_⟩ := root
  obtain ⟨d,m,u⟩ := included hw legal fit ok
  have yes := v ⟨A,r,rfl,no⟩ st fa
  exact all d m yes _ (List.mem_map_of_mem u) ⟨T,z,h,p,e,g⟩

end T26.Twin.Search.Packed.Pilot.Batch.Bare
end
end
