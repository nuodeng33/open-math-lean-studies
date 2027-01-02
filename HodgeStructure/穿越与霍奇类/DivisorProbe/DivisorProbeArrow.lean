import DivisorProbeCurve

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {R : Type*} [CommRing R]

/-- Pair the two choices of a new sign with the even and odd lists.
    The first entry is handled separately to avoid a division by two. -/
def packet (x : R) : List R → R × R
  | [] => (1+x, 1-x)
  | y :: ys =>
      let p := packet x ys
      ((1+y)*p.1 + (1-y)*p.2, (1+y)*p.2 + (1-y)*p.1)

theorem packet_pos (x y : R) (ys : List R) :
    (packet x (y::ys)).1 =
      (1+y)*(packet x ys).1 + (1-y)*(packet x ys).2 := rfl

theorem packet_neg (x y : R) (ys : List R) :
    (packet x (y::ys)).2 =
      (1+y)*(packet x ys).2 + (1-y)*(packet x ys).1 := rfl

end DivisorProbe
