module
public import T26.Scan26.DoubleLaw
@[expose] public section
noncomputable section
open T26.Search T26.Twin.Search T26.Twin.Search.Packed
namespace T26.Twin.Search.Packed.Pilot.Batch.Bare
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option synthInstance.maxSize 4096

def bins (t : Tables26) :=
  (List.range (min t.d4 8+1)).flatMap fun a =>
  (List.range (t.d7+1)).flatMap fun d =>
  (List.range t.d8).flatMap fun f =>
  (List.range (min t.d5 8+1)).flatMap fun b =>
    let k := 8-a-b-d-f
    if a+b+d+f≤8 ∧ k≤t.d6 then [Tables26.mk a b k d (f+1)] else []

def count (w : List Nat) (i : Nat) := (w.filter (· == i)).length
theorem total (w : List Nat) (q : ∀ i∈w, i∈Prefix.allowed) :
    count w 4+count w 5+count w 6+count w 7+count w 8=w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have e := ih (fun i h => q i (List.mem_cons_of_mem _ h))
    have z := q x (List.mem_cons_self ..)
    simp [Prefix.allowed] at z
    unfold count at *
    rcases z with rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

theorem included {w : List Nat} {t : Tables26} (hw : w.length=8) (q : ∀ i∈w, i∈Prefix.allowed)
    (fit : Wheel.fits t 8 w=true) (ok : Wheel.unique w=true) :
    ∃ d∈bins t, (Wheel.key w,Wheel.header 8 w)∈Prefix.start d 8 := by
  have limits : Prefix.size t (8::w) := fun i h => of_decide_eq_true (List.all_eq_true.mp fit i h)
  have a : count w 4 ≤ t.d4 := limits 4 (by decide)
  have b : count w 5 ≤ t.d5 := limits 5 (by decide)
  have c : count w 6 ≤ t.d6 := limits 6 (by decide)
  have d : count w 7 ≤ t.d7 := limits 7 (by decide)
  have f : count w 8+1 ≤ t.d8 := limits 8 (by decide)
  have z := total w q
  refine ⟨⟨count w 4,count w 5,count w 6,count w 7,count w 8+1⟩,?_,Prefix.covered _ 8 w hw q ?_ ok⟩
  · unfold bins
    refine List.mem_flatMap.mpr ⟨count w 4,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨count w 7,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨count w 8,List.mem_range.mpr (by omega),?_⟩
    refine List.mem_flatMap.mpr ⟨count w 5,List.mem_range.mpr (by omega),?_⟩
    dsimp only
    rw [if_pos (by omega),show 8-count w 4-count w 5-count w 7-count w 8=count w 6 by omega]
    exact List.mem_singleton_self _
  · unfold Wheel.fits
    apply List.all_eq_true.mpr
    intro i hi
    simp at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl <;> exact decide_eq_true (Nat.le_refl _)

def Slice (s : List Span) (roots : List Nat) :=
  ((s.flatMap (readSpan 8)).map Prod.snd)=roots
theorem glue {a b : List Span} {l r : List Nat} (x : Slice a l) (y : Slice b r) :
    Slice (a++b) (l++r) := by
  unfold Slice at *
  rw [List.flatMap_append,List.map_append,x,y]

def Words (d : Tables26) (roots : List Nat) := (Prefix.start d 8).map Prod.snd=roots
theorem whole {d : Tables26} {s : List Span} {roots : List Nat}
    (w : Slice s roots) (v : spans d 8=s) : Words d roots := by
  unfold Slice at w
  rw [←v,spans,recoverSpan] at w
  exact w
end T26.Twin.Search.Packed.Pilot.Batch.Bare
end
end
