module
public meta import T26Reader
public meta section
open Lean Elab Command
namespace SlimRead
partial def inflate (v width skip n : Nat) : Nat := Id.run do
  if n ≤ 1 then return v
  let k := n/2
  let w := k*width
  return (inflate (v &&& ((1 <<< w)-1)) width skip k) |||
    ((inflate (v >>> w) width skip (n-k)) <<< (k*skip))
elab "readSlim " s:str : command => do
  numbersOf (← dataFile s) fun id v => do
    let tag := v &&& 255
    let a := v >>> 8
    let z := if tag == 0 then a else inflate a 48 (tag*96) ((a.log2 / 48)+1)
    if id.startsWith "Common16" then addNumber (.mkSimple id) z true else addNumber (← ownName (.mkSimple id)) z false
def ones : Nat := ((1 <<< (96*972)) - 1) / ((1 <<< 96)-1)
def slice (x n b : Nat) := Nat.land (Nat.shiftRight x n) (Nat.mul ones b)
def mul (w a : Nat) :=
  let q := slice (Nat.mul w (Nat.div (Nat.shiftLeft a 52) 10000000)) 52 1099511627775
  let r := Nat.sub (Nat.mul w a) (Nat.mul q 10000000)
  Nat.add q (slice (Nat.add r (Nat.mul ones 23554432)) 25 1)
def line (w p : Nat) :=
  Nat.add (mul w (Nat.land p 4294967295))
    (Nat.mul ones (Nat.land (Nat.shiftRight p 64) 281474976710655))
def lower (x y : Nat) :=
  let bits := slice (Nat.sub (Nat.add x (Nat.mul ones 281474976710656)) y) 48 1
  let mask := Nat.mul bits 281474976710655
  Nat.add (Nat.sub x (Nat.land x mask)) (Nat.land y mask)
def env (w p : Nat) : Nat → Nat
 | 0 => line w p
 | n+1 => lower (line w p) (env w (Nat.shiftRight p 128) n)

def offer (y z d : Nat) : Nat := Id.run do
  let mut w := d
  let mut v := 0
  for i in [0:(d &&& 255)] do
    let m := (w >>> 8) &&& 255
    let p := (w >>> 16) &&& ((1 <<< (128*m))-1)
    w := w >>> (8+128*m)
    v := v ||| ((env (if i%2 == 0 then y else z) p (m-1)) <<< (93312*i))
  return v
elab "readSides " s:str : command => do
  let y ← IO.mkRef (0 : Nat)
  let z ← IO.mkRef (0 : Nat)
  numbersOf (← dataFile s) fun id v => do
    if id.startsWith "Common16" then
      if id.endsWith "Y" then y.set v
      if id.endsWith "Z" then z.set v
      addNumber (.mkSimple id) v true
    else
      let a ← y.get
      let b ← z.get
      let x := if id.contains "H" then offer a b v else v
      addNumber (← ownName (.mkSimple id)) x false
end SlimRead
