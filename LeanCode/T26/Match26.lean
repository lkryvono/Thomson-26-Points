module
public import T26.Roof13

@[expose] public section
namespace T26
theorem Sorted.Roof.stitch (r : Sorted.Roof) (k n m : ℕ) (u : k+n=m)
    (e : r.group 0 k = true) (h : r.group k n = true) :
    r.group 0 m = true := u ▸ r.append e h
end T26
