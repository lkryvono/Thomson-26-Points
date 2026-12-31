module
public import T26.R5.Packed
public import T26.Signed26.NetReady
public import T26.N26.Net

/-!
# The net around the reference configuration

`hasNet` joins the certificates of the net (`N26.Net`), the reference configuration in the frame of these
certificates (`Signed26.NetReady`), and the Gram matrices that the boxes use.
-/
@[expose] public section
namespace T26.Ball.Cert.Packed
noncomputable section
open scoped RealInnerProductSpace
open T26.Ball.NetGrams
set_option maxRecDepth 100000

def alike (f g : Nat → Nat → Int) : Bool :=
  (List.finRange 26).all fun i => (List.finRange 26).all fun j => i == j || f i.val j.val == g i.val j.val
def slotZ (c i j : Nat) : Int := (at40 c (pid i j) : Int) - 100000000000
theorem alike_spec {f g : Nat → Nat → Int} (h : alike f g = true) (i j : Fin 26) (ne : i ≠ j) :
    f i.val j.val = g i.val j.val := by
  have q := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j (List.mem_finRange j)
  simpa [ne] using q
theorem same0 : ∀ i j : Fin 26, i ≠ j → slotZ gram0 i j = Signed26.Orbit.gramInt i j := by decide +kernel
theorem same1 : alike (slotZ gram1) (Net.gramZ N26.z1 26) = true := by decide +kernel
theorem same2 : alike (slotZ gram2) (Net.gramZ N26.z2 26) = true := by decide +kernel

theorem hasNet {d : Thomson26.Parameters} (hd : Thomson26.IsReference d) : HasNet d := by
  obtain ⟨U,near,adm,st,e,low,g⟩ := Signed26.Orbit.net_ready hd
  have r : Net.Ref N26.x0 N26.eU (U ∘ Thomson26.X d : Config 26) :=
    ⟨near,adm.2,st,by simpa [N26.eU,Signed26.Orbit.eU] using low⟩
  refine ⟨U ∘ Thomson26.X d,Net.centres _ N26.xc,_,_,_,_,?_,N26.tube26 r,?_,?_,e,⟨U,fun i => rfl⟩,?_⟩
  · norm_num
  · norm_num [radius]
  · norm_num
  · intro k i j ne
    fin_cases k
    · have q := g i j ne
      have s : entry gram0 i j = Signed26.Orbit.gramInt i j := same0 i j ne
      change |10^11 * ⟪(U ∘ Thomson26.X d) i,(U ∘ Thomson26.X d) j⟫ - (entry gram0 i j : ℝ)| ≤ 64
      rw [s]
      exact q.trans (by norm_num)
    · have q := N26.table26 (P := (U ∘ Thomson26.X d : Config 26)) 1 (by decide) i j
      have s : entry gram1 i j = Net.gramZ N26.z1 26 i j := alike_spec same1 i j ne
      change |_ - (entry gram1 i j : ℝ)| ≤ 64
      rw [s]; exact q
    · have q := N26.table26 (P := (U ∘ Thomson26.X d : Config 26)) 2 (by decide) i j
      have s : entry gram2 i j = Net.gramZ N26.z2 26 i j := alike_spec same2 i j ne
      change |_ - (entry gram2 i j : ℝ)| ≤ 64
      rw [s]; exact q
end
end T26.Ball.Cert.Packed
