module
public import T26.TriCert
public import T26.TriJoin
public import T26.TriData26

@[expose] public section
namespace T26
open CaseGeometry

theorem noThree26 {Y : Config} (hy : minimizes Y) (b : Bounds26 Y) (A : Faceted Y) : A.NoThree :=
  Fan.noThree_of (Two.triCert_of Two.tri26_ok) hy.1
    (by unfold Two.U; linarith [Orbit.minimum_ceiling hy]) b A
end T26

-- The local theorem audit includes private lemmas.
