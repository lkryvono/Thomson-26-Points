module
public import T26.Scan26.DoubleLaw
@[expose] public section
noncomputable section
open T26.Search T26.Twin.Search T26.Twin.Search.Packed
namespace T26.Twin.Search.Packed.Pilot.Batch.Bare
open Wheel Prefix
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
def number (a b c d e f g h : Nat) := (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul (Nat.add (Nat.mul 0 6) (Nat.sub a 3)) 6) (Nat.sub b 3)) 6) (Nat.sub c 3)) 6) (Nat.sub d 3)) 6) (Nat.sub e 3)) 6) (Nat.sub f 3)) 6) (Nat.sub g 3)) 6) (Nat.sub h 3))
def passes (a b c d e f g h : Nat) := ((decide (number a b c d e f g h ≤ number a b c d e f g h) && decide (number a b c d e f g h ≤ number a h g f e d c b)) && ((decide (number a b c d e f g h ≤ number b c d e f g h a) && decide (number a b c d e f g h ≤ number b a h g f e d c)) && ((decide (number a b c d e f g h ≤ number c d e f g h a b) && decide (number a b c d e f g h ≤ number c b a h g f e d)) && ((decide (number a b c d e f g h ≤ number d e f g h a b c) && decide (number a b c d e f g h ≤ number d c b a h g f e)) && ((decide (number a b c d e f g h ≤ number e f g h a b c d) && decide (number a b c d e f g h ≤ number e d c b a h g f)) && ((decide (number a b c d e f g h ≤ number f g h a b c d e) && decide (number a b c d e f g h ≤ number f e d c b a h g)) && ((decide (number a b c d e f g h ≤ number g h a b c d e f) && decide (number a b c d e f g h ≤ number g f e d c b a h)) && ((decide (number a b c d e f g h ≤ number h a b c d e f g) && decide (number a b c d e f g h ≤ number h g f e d c b a)) && true))))))))
def code4 (a b c d e f g h : Nat) : Nat := (((((((((((((((((((((((((((((((0 ||| (if decide (a=4) then 2 else 0)) ||| (if decide (b=4) then 4 else 0)) ||| (if decide (c=4) then 8 else 0)) ||| (if decide (d=4) then 16 else 0)) ||| (if decide (e=4) then 32 else 0)) ||| (if decide (f=4) then 64 else 0)) ||| (if decide (g=4) then 128 else 0)) ||| (if decide (h=4) then 256 else 0)) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0)
def code5 (a b c d e f g h : Nat) : Nat := (((((((((((((((((((((((((((((((0 ||| (if decide (a=5) then 2 else 0)) ||| (if decide (b=5) then 4 else 0)) ||| (if decide (c=5) then 8 else 0)) ||| (if decide (d=5) then 16 else 0)) ||| (if decide (e=5) then 32 else 0)) ||| (if decide (f=5) then 64 else 0)) ||| (if decide (g=5) then 128 else 0)) ||| (if decide (h=5) then 256 else 0)) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0)
def code6 (a b c d e f g h : Nat) : Nat := (((((((((((((((((((((((((((((((0 ||| (if decide (a=6) then 2 else 0)) ||| (if decide (b=6) then 4 else 0)) ||| (if decide (c=6) then 8 else 0)) ||| (if decide (d=6) then 16 else 0)) ||| (if decide (e=6) then 32 else 0)) ||| (if decide (f=6) then 64 else 0)) ||| (if decide (g=6) then 128 else 0)) ||| (if decide (h=6) then 256 else 0)) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0)
def code7 (a b c d e f g h : Nat) : Nat := (((((((((((((((((((((((((((((((0 ||| (if decide (a=7) then 2 else 0)) ||| (if decide (b=7) then 4 else 0)) ||| (if decide (c=7) then 8 else 0)) ||| (if decide (d=7) then 16 else 0)) ||| (if decide (e=7) then 32 else 0)) ||| (if decide (f=7) then 64 else 0)) ||| (if decide (g=7) then 128 else 0)) ||| (if decide (h=7) then 256 else 0)) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0)
def code8 (a b c d e f g h : Nat) : Nat := (((((((((((((((((((((((((((((((1 ||| (if decide (a=8) then 2 else 0)) ||| (if decide (b=8) then 4 else 0)) ||| (if decide (c=8) then 8 else 0)) ||| (if decide (d=8) then 16 else 0)) ||| (if decide (e=8) then 32 else 0)) ||| (if decide (f=8) then 64 else 0)) ||| (if decide (g=8) then 128 else 0)) ||| (if decide (h=8) then 256 else 0)) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0) ||| 0)
def head8 (a b c d e f g h : Nat) : Nat := (((((((((((14937179513366185743212593010066702086772372957532047369426517122682170950812158 ||| (((code8 a b c d e f g h) &&& 4294967295) <<< 928)) ||| 0) ||| 21346460533788919284519405274242223569777986483196177335793464768315587346629586815294186452968940923635675124529379096908025159988401568837313025637094816992213396738907647666268547064772692509209986847258022274381354648618645982246775107080075398775122305482891158224636012555245462645652245666856960) ||| 0) ||| 0) ||| 0) ||| (((code4 a b c d e f g h) &&& 4294967295) <<< 1120)) ||| (((code5 a b c d e f g h) &&& 4294967295) <<< 1152)) ||| (((code6 a b c d e f g h) &&& 4294967295) <<< 1184)) ||| (((code7 a b c d e f g h) &&& 4294967295) <<< 1216)) ||| 0)
theorem kn (a b c d e f g h : Nat) : key [a,b,c,d,e,f,g,h] = number a b c d e f g h := by rfl
theorem turn00 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 0 false = [a,b,c,d,e,f,g,h ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn01 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 0 true = [a,h,g,f,e,d,c,b ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn10 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 1 false = [b,c,d,e,f,g,h,a ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn11 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 1 true = [b,a,h,g,f,e,d,c ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn20 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 2 false = [c,d,e,f,g,h,a,b ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn21 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 2 true = [c,b,a,h,g,f,e,d ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn30 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 3 false = [d,e,f,g,h,a,b,c ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn31 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 3 true = [d,c,b,a,h,g,f,e ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn40 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 4 false = [e,f,g,h,a,b,c,d ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn41 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 4 true = [e,d,c,b,a,h,g,f ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn50 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 5 false = [f,g,h,a,b,c,d,e ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn51 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 5 true = [f,e,d,c,b,a,h,g ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn60 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 6 false = [g,h,a,b,c,d,e,f ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn61 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 6 true = [g,f,e,d,c,b,a,h ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn70 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 7 false = [h,a,b,c,d,e,f,g ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem turn71 (a b c d e f g h : Nat) : turn [a,b,c,d,e,f,g,h] 7 true = [h,g,f,e,d,c,b,a ] := by simp [turn,show List.range 8=[0,1,2,3,4,5,6,7] by decide]
theorem bound (a b c d e f g h : Nat) : List.range ([a,b,c,d,e,f,g,h] : List Nat).length = [0,1,2,3,4,5,6,7] := by rfl
theorem col29 (a b c d e f g h : Nat) : tab (column 8 [a,b,c,d,e,f,g,h] 29) 32 = code8 a b c d e f g h := by simp [tab,column,code8]
theorem col35 (a b c d e f g h : Nat) : tab (column 8 [a,b,c,d,e,f,g,h] 35) 32 = code4 a b c d e f g h := by simp [tab,column,code4]
theorem col36 (a b c d e f g h : Nat) : tab (column 8 [a,b,c,d,e,f,g,h] 36) 32 = code5 a b c d e f g h := by simp [tab,column,code5]
theorem col37 (a b c d e f g h : Nat) : tab (column 8 [a,b,c,d,e,f,g,h] 37) 32 = code6 a b c d e f g h := by simp [tab,column,code6]
theorem col38 (a b c d e f g h : Nat) : tab (column 8 [a,b,c,d,e,f,g,h] 38) 32 = code7 a b c d e f g h := by simp [tab,column,code7]
theorem head_eq (a b c d e f g h : Nat) : header 8 [a,b,c,d,e,f,g,h] = head8 a b c d e f g h := by
  let fields := fun i => tab (column 8 [a,b,c,d,e,f,g,h] i) 32
  have step (i : Nat) : Relay.collect fields (i+1) =
      Relay.collect fields i ||| ((tab (column 8 [a,b,c,d,e,f,g,h] i) 32 &&& 4294967295) <<< (32*i)) := by rfl
  change Relay.collect fields 40 = _
  rw [step 39,step 38,step 37,step 36,step 35,step 34,step 33,step 32,step 31,step 30,step 29]
  rw [col29,col35,col36,col37,col38]
  have pre (i : Nat) (hi : i≤29) :
      Relay.collect fields i=Relay.collect (fun j => tab (plane 8 j) 32) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [step,ih (by omega),show column 8 [a,b,c,d,e,f,g,h] i=plane 8 i by
        funext j; unfold column; rw [if_neg (by omega),if_pos (by omega)]]
      rfl
  rw [pre 29 (by decide),show Relay.collect (fun j => tab (plane 8 j) 32) 29=14937179513366185743212593010066702086772372957532047369426517122682170950812158 by decide +kernel]
  rw [show tab (column 8 [a,b,c,d,e,f,g,h] 30) 32=0 by change tab (plane 8 30) 32=_;decide +kernel,show tab (column 8 [a,b,c,d,e,f,g,h] 31) 32=510 by change tab (plane 8 31) 32=_;decide +kernel,show tab (column 8 [a,b,c,d,e,f,g,h] 32) 32=0 by change tab (plane 8 32) 32=_;decide +kernel,show tab (column 8 [a,b,c,d,e,f,g,h] 33) 32=0 by change tab (plane 8 33) 32=_;decide +kernel,show tab (column 8 [a,b,c,d,e,f,g,h] 34) 32=0 by change tab (plane 8 34) 32=_;decide +kernel]
  rw [show tab (column 8 [a,b,c,d,e,f,g,h] 39) 32=0 by change tab (fun _ => false) 32=0;decide +kernel]
  rfl

theorem ok_eq (a b c d e f g h : Nat) : unique [a,b,c,d,e,f,g,h]=passes a b c d e f g h := by
  unfold unique
  rw [bound]
  simp only [List.all_cons,List.all_nil,turn00,turn01,turn10,turn11,turn20,turn21,turn30,turn31,turn40,turn41,turn50,turn51,turn60,turn61,turn70,turn71,kn]
  rfl
def leaf (q : List Nat) : List Nat :=
  match q with
  | [h,g,f,e,d,c,b,a] => if passes a b c d e f g h then [head8 a b c d e f g h] else []
  | _ => if unique q.reverse then [header 8 q.reverse] else []

theorem atLeaf (q : List Nat) :
    (Prefix.loop 8 0 ⟨0,0,0,0,0⟩ q 0).map Prod.snd=leaf q := by
  unfold leaf
  split <;> rw [Prefix.loop]
  · simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,head_eq,ok_eq]
    split <;> rfl
  · split <;> rfl

def descend (first : Nat) (t : Tables26) (q : List Nat) : Nat → List Nat
  | 0 => leaf q
  | k+1 => allowed.flatMap fun i =>
    if first≤i ∧ 0<classCount t i then descend (if first=0 then i else first) (Prefix.push t i) (i::q) k else []

theorem descend_eq (x : Nat) (t : Tables26) (q : List Nat) (m : Nat) :
    (Prefix.loop 8 x t q m).map Prod.snd = descend x t q m := by
  induction m generalizing x t q with
  | zero => exact atLeaf q
  | succ m ih =>
    rw [Prefix.loop,descend,List.map_flatMap]
    refine congrArg (fun f => List.flatMap f allowed) ?_
    funext i
    split
    · apply ih
    · rfl

def fast : Span → List Nat
  | (x,a,b,c,d,e,q,r) => descend x ⟨a,b,c,d,e⟩ q r
theorem fast_eq (s : List Span) :
    ((s.flatMap (readSpan 8)).map Prod.snd)=s.flatMap fast := by
  rw [List.map_flatMap]
  refine congrArg (fun f => List.flatMap f s) ?_
  funext a
  obtain ⟨x,a,b,c,d,e,q,r⟩ := a
  exact descend_eq _ _ _ _
end T26.Twin.Search.Packed.Pilot.Batch.Bare
end
end
