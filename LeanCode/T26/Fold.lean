module
meta import T26Reader
public import T26.FoldBase

@[expose] public section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

structure Lookup26 where
  found : Nat
  fees : Nat
  slice : Nat

structure Pay26 where
  maps : State26
  remaining : Nat
  tape : Nat
  bad : Nat

noncomputable section

def faceTable26 (t : Nat) : FoldTable26 :=
  ⟨Nat.land t 4294967295, Nat.land (Nat.shiftRight t 32) (mask26 768),
    Nat.land (Nat.shiftRight t 800) 4294967295, Nat.shiftRight t 832⟩

-- The external price assertion gives the fee on each supplied 18-bit key.
-- One key is compared to 4096 requests simultaneously, in 32-bit cells.
def direct26 (keys slice count : Nat) : Lookup26 :=
  let o := ones26 4096
  let k := Nat.land keys (Nat.mul o 262143)
  let guardBits := Nat.mul o 2147483647
  Nat.rec (motive := fun _ => Lookup26) ⟨0,0,slice⟩ (fun _ s =>
    let key := Nat.land s.slice 262143
    let fee := Nat.land (Nat.shiftRight s.slice 18) 1048575
    let diff := Nat.xor k (Nat.mul o key)
    let hit := Nat.xor o (Nat.land o (Nat.shiftRight (Nat.add diff guardBits) 31))
    ⟨Nat.lor s.found hit, Nat.lor s.fees (Nat.mul hit fee), Nat.shiftRight s.slice 40⟩) count

def payPacket26 (t : FoldTable26) (s : Pay26) : Pay26 :=
  let count := Nat.land s.tape 4294967295
  let a := Nat.shiftRight s.tape 32
  let b := Nat.shiftRight a 6144
  let c := Nat.shiftRight b 61440
  let d := Nat.shiftRight c 512
  let e := Nat.shiftRight d 12288
  let points := faces26 s.maps ⟨Nat.land a (mask26 6144),Nat.land b (mask26 61440),
    Nat.land c (mask26 512),Nat.land d (mask26 12288)⟩ t
  let bits := Nat.mul 40 count
  let priced := direct26 points.keys (Nat.land e (mask26 bits)) count
  let err := Nat.lor (Nat.xor priced.found (ones26 4096)) (retire26 points ⟨priced.fees⟩)
  -- A short final tail is covered by the last 64 entries overlapping the prior packet.
  let take := Bool.rec 64 (Nat.min 64 (Nat.sub s.remaining 64)) (Nat.ble 65 s.remaining)
  ⟨nextPacket26 s.maps ⟨Nat.mul 32 take⟩, Nat.sub s.remaining take, Nat.shiftRight e bits,
    Nat.lor s.bad (Nat.lor (Nat.sub 64 s.remaining) err)⟩

def payment26 (s : Run26) (costs route stages cuts tape packets : Nat) : Pay26 :=
  let paid := trim26 {s.archive with active := s.archive.paid}
  let x := down26 paid (ones26 s.slots) route stages
  let initial := Nat.lor x.bad (Nat.xor x.active (mask26 (Nat.mul 32 cuts)))
  Nat.rec (motive := fun _ => Pay26) ⟨x,cuts,tape,initial⟩
    (fun _ p => payPacket26 (faceTable26 costs) p) packets

def allPaid26 (s : Pay26) : Nat :=
  Nat.lor s.bad (Nat.lor s.remaining (Nat.lor s.maps.active s.tape))

-- Check and pay in one reduction, sharing the generated archive.
def full31 (t : Tables26) (b : Size26) (d : Data26)
    (costs route stages cuts tape packets : Nat) : Nat :=
  let s := levels26 t d b.levels
  let p := payment26 s costs route stages cuts tape packets
  Nat.lor (check26 t b d) (allPaid26 p)

end
