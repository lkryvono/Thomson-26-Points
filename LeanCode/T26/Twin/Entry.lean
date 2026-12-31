module
meta import T26Reader
public import T26.Legal
public import T26.Price26
public import T26.Wide
public import T26.Forest
@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
circuit26 "Entry.bin"
noncomputable section

def tw_step26 (t : Tables26) (s : Run26) : Run26 :=
  let v := s.tape
  let w := Nat.land v 65535
  let o := ones26 w
  let a := Nat.mul o 4294967295
  let bits := Nat.shiftLeft w 5
  let x := Nat.shiftRight v 32
  let x₁ := Nat.shiftRight x bits
  let x₂ := Nat.shiftRight x₁ bits
  let x₃ := Nat.shiftRight x₂ bits
  let code := Nat.land x₃ a
  let h : Hints26 := ⟨w, o, Nat.land x a, Nat.land x₁ a, Nat.land x₂ a, code⟩
  let p := up26 s.frontier o (Nat.shiftRight code 8) (Nat.land (Nat.shiftRight v 16) 15)
  let y := fill26 p a (Nat.land (Nat.shiftRight v 20) 15)
  let z := tw_branch26 t y h ⟨p.active, 0⟩
  let q := down26 (trim26 z) o (Nat.shiftRight code 20) (Nat.land (Nat.shiftRight v 24) 15)
  ⟨q, append26 s.archive z ⟨bits⟩, Nat.shiftRight x₃ bits, Nat.add s.slots w⟩

def tw_levels26 (t : Tables26) (d : Data26) (n : Nat) : Run26 :=
  Nat.rec (motive := fun _ => Run26) (start26 d) (fun _ s => tw_step26 t s) n

def tw_price26 (t : Tables26) (b : Size26) (d : Data26) (s : Run26) : Bill26 :=
  let packed := down26 (deaths26 s.archive) (ones26 s.slots) d.down b.compress
  let o := ones26 b.terms
  let a := Nat.mul o 4294967295
  let p := up26 packed o d.up b.expand
  let y := fill26 p a b.spread
  let bits := Nat.shiftLeft b.terms 5
  let x := d.bill
  let x₁ := Nat.shiftRight x bits
  let x₂ := Nat.shiftRight x₁ bits
  let x₃ := Nat.shiftRight x₂ bits
  tw_bill26 t y ⟨b.terms, o, Nat.land x a, Nat.land x₁ a, Nat.land x₂ a, Nat.land x₃ a⟩ ⟨p.active, 0⟩

-- Spreading and Beneš sorting of key/fee pairs against the supplied slice.

def tw_check26 (t : Tables26) (b : Size26) (d : Data26) : Nat :=
  let s := tw_levels26 t d b.levels
  let bill := tw_price26 t b d s
  Nat.lor (end26 s b.slots) (Nat.lor bill.bad (lookup26 b d bill.key))

def tw_forest26 (n : Nat) (t : Tables26) (b : Size26) (d : Data26) : Nat :=
  let roots : Run26 := ⟨fan26 n d.root, root26 0, d.tree, 0⟩
  let s := Nat.rec (motive := fun _ => Run26) roots (fun _ s => tw_step26 t s) b.levels
  let bill := tw_price26 t b d s
  Nat.lor (end26 s b.slots) (Nat.lor bill.bad (lookup26 b d bill.key))

def tw_checkWide (t : Tables26) (b : Size26) (d : Data26)
    (costs route stages cuts tape : Nat) : Nat :=
  let s := tw_levels26 t d b.levels
  let paid := trim26 {s.archive with active := s.archive.paid}
  let x := down26 paid (ones26 s.slots) route stages
  let initial := Nat.lor x.bad (Nat.xor x.active (mask26 (Nat.mul 32 cuts)))
  let f := payWide (faceTable26 costs) x tape cuts
  Nat.lor (tw_check26 t b d) (Nat.lor initial f)

end
