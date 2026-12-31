module
public import T26.Maps26.Check
public import T26.QuickProof
public import T26.MixNatProof
import all T26.Certificates.Labeledge.Labeledge1
import all T26.Certificates.LabelnearA.LabelnearA

/-!
# The certificates of `Maps26.Check` are correct
-/

@[expose] public section
namespace Maps26
open T26.Labels

/-- One of the two tables excludes the triangulation, or it is in one of the two lists. -/
def Fate (s : Nat) : Prop :=
  Deletes edge1 s ∨ Deletes nearA s ∨ s ∈ singles ∨ s ∈ branches

theorem getD_mem {l : List Nat} {i s : Nat} (h : s = l.getD i 0) (p : 0 < s) : s ∈ l := by
  by_cases q : i < l.length
  · rw [List.getD_eq_getElem _ _ q] at h
    exact h ▸ List.getElem_mem q
  · rw [List.getD_eq_default _ _ (by omega)] at h
    omega

theorem one_sound {s : Nat} {c : Cert} (h : one s c = true) : Fate s := by
  cases c with
  | plain b w e =>
    cases b
    · exact .inr (.inl (Plain.quick_deletes (p := nearAPlain) (c := ⟨s,w,e⟩) h))
    · exact .inl (Plain.quick_deletes (p := edge1Plain) (c := ⟨s,w,e⟩) h)
  | mix b d w e l =>
    cases b
    · exact .inr (.inl (Mix.priced_deletes (p := nearAPlain) (w := ⟨s,d,w,e,l⟩) h))
    · exact .inl (Mix.priced_deletes (p := edge1Plain) (w := ⟨s,d,w,e,l⟩) h)
  | rest b i =>
    simp only [one,Bool.and_eq_true,Nat.beq_eq,Nat.blt_eq] at h
    have m := getD_mem h.1 h.2
    cases b
    · exact .inr (.inr (.inl m))
    · exact .inr (.inr (.inr m))

theorem sound : ∀ {l : List Nat} {cs : List Cert}, check l cs = true → ∀ s ∈ l, Fate s
  | [], _, _, _, h => absurd h List.not_mem_nil
  | _::_, [], h, _, _ => by simp [check] at h
  | s::ss, c::cs, h, t, m => by
    simp only [check,Bool.and_eq_true] at h
    rcases List.mem_cons.mp m with rfl|m
    · exact one_sound h.1
    · exact sound h.2 t m

theorem nil : ∀ s ∈ ([] : List Nat), Fate s := fun _ h => absurd h List.not_mem_nil
theorem append {a b : List Nat} (h : ∀ s ∈ a, Fate s) (k : ∀ s ∈ b, Fate s) :
    ∀ s ∈ List.append a b, Fate s := fun s m => (List.mem_append.mp m).elim (h s) (k s)
end Maps26
end
