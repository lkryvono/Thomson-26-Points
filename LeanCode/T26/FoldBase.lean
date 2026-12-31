module
meta import T26Reader
public import T26.Search

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure FoldHints26 where
  status : Nat
  faces : Nat
  lengths : Nat
  exchanges : Nat

structure FoldTable26 where
  totals : Nat
  weights : Nat
  base : Nat
  perFace : Nat

structure Charge26 where
  bad : Nat
  amount : Nat
  target : Nat
  keys : Nat

circuit26 "FoldBase.bin"
