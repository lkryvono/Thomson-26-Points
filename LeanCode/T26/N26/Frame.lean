module
public import T26.Net.Join
public import T26.N26.Points
@[expose] public section
/-! The centres of the net for 26 points: lengths and frames. -/
namespace N26
open Net
set_option maxRecDepth 100000
theorem frames : Frames 26 2 xc 9065988 where
  unit b h1 h2 := by
    have : allB (fun k => unitOk (xc (Nat.add 1 k)) 26) 2 = true := by decide +kernel
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact allB_iff this k (by omega)
  frame := by
    have : allB (fun b => frameOk (xc b) 26 9065988) 3 = true := by decide +kernel
    exact allB_iff this
end N26
