module
meta import T26Reader
public import T26.Match

@[expose] public section
theorem pullL26 {u v : Nat} (h : Nat.lor u v = 0) : u=0 := (Nat.or_eq_zero_iff.mp h).1
theorem pullR26 {u v : Nat} (h : Nat.lor u v = 0) : v=0 := (Nat.or_eq_zero_iff.mp h).2
