module
public import T26.Gauge26
public import T26.Warehouse26
@[expose] public section
namespace T26.Early
noncomputable section
set_option maxHeartbeats 1600000
noncomputable def tap (n : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive:=fun _ => Bool) (f 0) (fun k _ => f (Nat.succ k)) n
theorem taps (k : Nat) (f : Nat → Bool) : tap k f = f k := by cases k <;> rfl
noncomputable def every (p : Nat → Bool) : Nat → Bool
| 0 => true
| n+1 => every p n && p n
theorem get {p : Nat → Bool} {n i : Nat} (h : every p n = true) (u : i<n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ u) with a|a
    · exact a.symm ▸ h.2
    exact ih h.1 a
noncomputable def index (x y z : Nat) :=
  Nat.add (Nat.add (Nat.div (Nat.mul (Nat.mul z (Nat.add z 1)) (Nat.add z 2)) 6)
    (Nat.div (Nat.mul y (Nat.add y 1)) 2)) x
noncomputable def one (z j : Nat) :=
  tap (Nat.shiftRight z (Nat.mul 40 j)) fun t =>
  tap (Nat.land t 262143) fun k =>
  Nat.ble (Nat.land (Nat.shiftRight t 18) 1048575)
    (Nat.land (Nat.shiftRight Common16Gauge26 (Nat.mul 24
      (index (Nat.mod k 64) (Nat.mod (Nat.div k 64) 64) (Nat.div k 4096)))) 16777215)
theorem faces {z n : Nat} (h : every (one z) n = true) : Gauge.Single.seen z n = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have t := get h (List.mem_range.mp hi)
  rw [one,taps,taps] at t
  exact t
theorem twin {z n : Nat} (h : every (one z) n = true) : Gauge.Double.seen z n = true := by
  apply List.all_eq_true.mpr
  intro i hi
  have t := get h (List.mem_range.mp hi)
  rw [one,taps,taps] at t
  exact t
theorem piece (p : Nat → Bool) (a n : Nat)
    (ok : every (fun i => tap (Nat.add a i) p) n = true) : Warehouse.Slice p a (a+n) := by
  intro i lo hi
  have h := get ok (show i-a < n by omega)
  rw [taps,show Nat.add a (i-a) = i by change a+(i-a)=i; omega] at h
  exact h
end
end T26.Early
