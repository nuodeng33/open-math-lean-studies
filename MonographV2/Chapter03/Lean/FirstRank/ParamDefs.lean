import FirstRank.Sliced
import FirstRank.WideMem
import FirstRank.Weighted

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 130000

variable {R : Type} [CommRing R]
variable {E : Type} [Field E] [CharZero E]

/-- Retain the thirteen differences together with all three free readouts. -/
def parameters (z : Point R) (u : R) (i : Fin 16) : R :=
  match i.val with
  | 0 => z.B - (2*u^2)
  | 1 => z.C1 - (3*u^3)
  | 2 => z.C0 - (5*u^4)
  | 3 => z.M - (z.K^2 + 7*u^2)
  | 4 => z.N - (z.A^3 + z.K^3 + 11*u^3)
  | 5 => z.I - (13*u^4)
  | 6 => z.J - (17*u^5)
  | 7 => z.L - (z.K^6 + 19*u^6)
  | 8 => z.a - (z.K^2 + 23*u^2)
  | 9 => z.p - (z.A^4 + 29*u^4)
  | 10 => z.y - (31*u^2)
  | 11 => z.f - (37*u^4)
  | 12 => z.o - (z.A^8 + 41*u^8)
  | 13 => z.u2
  | 14 => z.u1
  | _ => z.u0

end
end MultiplicationBudget.BReflection.FirstRank
