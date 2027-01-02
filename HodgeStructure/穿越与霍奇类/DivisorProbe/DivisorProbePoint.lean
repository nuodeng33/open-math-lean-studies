import DivisorProbeLink

namespace DivisorProbe

open Module Submodule
open scoped Classical

variable {R : Type*} [CommRing R]

theorem scaled_packet (x t : R) (ys : List R)
    (h : (2:R)^ys.length * t = x) :
    (packet t ys).1 - (2:R)^ys.length = x*ys.prod := by
  rw [(packet_form t ys).1,← h]
  ring

theorem invisible (x : R) : (1+x) + (1-x) = (2:R) := by ring

end DivisorProbe
