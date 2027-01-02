import DivisorProbeInteger

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {A : Type*} [AddCommGroup A]

theorem rank_stabilize {x e f k q m z b h v t u : A}
    (hx : x = e-f) (hf : f+q = m) (ht : k+m = t) (hz : z = e+q+k)
    (hu : u = t-v-v) (hb : b = z-h) :
    b + (h-u) = x+v+v :=
  rank_pair (stable_lift hx hf ht hz) hu hb

end DivisorProbe
