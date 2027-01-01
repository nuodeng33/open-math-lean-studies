import SwTail

namespace ScaleWords

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {a x y z : Module.End K V} {i j m n : ℕ}

variable {u v : Module.End K V}

theorem first (h : Pure a 1 x) (t : Tail x u) : High a 1 (x+u) :=
  (High.term le_rfl h).add (lower (tail_high h t) (by omega))

theorem top (h : Pure a 1 x) (g : Pure a 1 y)
    (t : Tail x u) (w : Tail y v) : High a 3 ((x+u)*(y+v)-x*y) := by
  have p := high_mul (High.term le_rfl h) (tail_high g w)
  have q := high_mul (tail_high h t) (first g w)
  rw [show (x+u)*(y+v)-x*y=x*v+u*(y+v) by noncomm_ring]
  exact p.add q

theorem extra (h : High a 1 x) (g : High a 1 y) :
    High a 1 ((1+x)*(1+y)-1) := by
  rw [show (1+x)*(1+y)-1=x+y+x*y by noncomm_ring]
  exact (h.add g).add (lower (high_mul h g) (by omega))

end ScaleWords
