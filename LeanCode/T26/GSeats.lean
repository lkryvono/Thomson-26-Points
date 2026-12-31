module
public import T26.Assembled26
public import T26.Seat26
@[expose] public section
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 32000
open G16
namespace X3
open T26 T26.Assembly T26.Census T26.Search T26.CaseGeometry
theorem impossible (k : ℕ) (u : 66 < 5*(k%32)+k/32%32+k/1024) : noClass k := by
  intro Y A a h
  obtain ⟨x,y,z,_⟩ := profile a
  rw [h] at x y z
  have := capacity a
  have hb := (Census.complete a.ready a.max a.eight).2.1
  omega
theorem seatOnly (k : ℕ) (v : k ∈ [395,396,428,1356,1387,1388,1421]) : noClass k := by
  apply impossible
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
