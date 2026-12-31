module
public import T26.R6.FacesN

/-!
In the convex hull of a minimizer every vertex has at most eight neighbours.
-/

@[expose] public section
namespace T26
theorem degree26 : Assembly.P11 := Rims.at_most_eight Wide.N.continuous Wide.N.certified
end T26
