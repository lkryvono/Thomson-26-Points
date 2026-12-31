module
meta import T26Reader
public import T26.Defs

@[expose] public section
theorem inline26 (f : Nat → Nat → State26) (z : State26) (a b m : Nat) (p : z=f a m) (q : a=b) :
    z=f b m := q ▸ p
