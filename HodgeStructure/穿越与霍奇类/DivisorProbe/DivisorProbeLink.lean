import DivisorProbeArrow

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {R : Type*} [CommRing R]

theorem packet_form (x : R) (ys : List R) :
    (packet x ys).1 = (2:R)^ys.length * (1 + x * ys.prod) ∧
    (packet x ys).2 = (2:R)^ys.length * (1 - x * ys.prod) := by
  induction ys with
  | nil => simp [packet]
  | cons y ys ih =>
    rw [packet_pos,packet_neg,ih.1,ih.2,List.prod_cons,List.length_cons,pow_succ]
    constructor <;> ring

end DivisorProbe
