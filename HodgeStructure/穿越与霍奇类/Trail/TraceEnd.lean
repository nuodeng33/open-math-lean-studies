import TraceLink

namespace TraceArc
open Finset OddSlice
variable {R I : Type*} [CommRing R] [Fintype I] {p : ℕ}

/-- Everything in the loop outside its first mixed block. -/
def tail (e : Arc R I p) : R :=
  e.v 0 ^ p + ∑ i ∈ range e.n, (e.v (i+1) ^ p +
    edge p (e.u (i+1)) (e.a (i+1)) (e.b (i+1)) (e.v (i+1)) (e.v (i+2)))

theorem first (e : Arc R I p) :
    energy e = edge p (e.u 0) (e.a 0) (e.b 0) (e.v 0) (e.v 1) + tail e := by
  rw [energy, total, sum_range_succ', tail]
  abel

theorem lift_private (e f : Arc R (Option I) p) (h : e.v (e.n+1) = e.v 0)
    (hc : e.a 0 ^ p + e.b e.n ^ p = 1)
    (u : I → R) (ρ t : R) (ht : e.a 0*ρ*e.b 0 = t)
    (he : e.u 0 = append u (ρ*f.v 0))
    (hs : (1-f.a 0 ^ p) * f.v 0 ^ p +
      (1-f.b f.n ^ p) * f.v (f.n+1)^p - (ρ*f.v 0)^p = 0) :
    ((∑ i, u i ^ p) - p*t*f.v 0*e.v 0*e.v 1*∏ i, u i) + tail e +
      energy f + f.v (f.n+1)^p = 0 := by
  apply private_joint e f h hc u ρ t _ ht _ hs
  rw [first, he]

end TraceArc
