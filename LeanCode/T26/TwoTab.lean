module
public import T26.TwoChecks
@[expose] public section
namespace T26.Two
def tab (n : Nat) (f : Nat → Int) : List Int := (List.range n).map f
end T26.Two
