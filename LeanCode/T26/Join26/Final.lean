module
public import T26.Join26.Parts
public import T26.Maps26.Keys
public import T26.BoxWhole
import T26.Certificates.AllBills.AllBills8

/-!
# The theorem for 26 points

`thomson26_parts` with the boxes: `whole` says that the list of the boxes names every triangulation that the search
leaves, `allBills8` that no box contains another minimizer.
-/

@[expose] public section
set_option Elab.async false
set_option autoImplicit false
noncomputable section
namespace T26
open Assembly.Production Join26

/-- There is exactly one minimizer of the energy of 26 points on the unit sphere, up to rotation, reflection and order
of the points: the configuration `X t` of `Thomson26.Statement`. -/
theorem thomson26 : Thomson26.Statement :=
  thomson26_parts (Maps26.keys whole).1 (Maps26.keys whole).2 allBills8
end T26
end
