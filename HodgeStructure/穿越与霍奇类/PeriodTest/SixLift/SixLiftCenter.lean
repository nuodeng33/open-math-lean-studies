import SixLiftBase

namespace SixLift
variable {R : Type*} [CommRing R]

/-- The sign + roots are the roots of this quadratic. -/
def plus (p r t : R) : R := p*t - 2*r*t^2 - p*r

theorem center_hit (s p l k r t : R) :
    (pencil s p 0 l k 0 0 0 0 t).hit r = s*(t-r)*plus p r t := by
  unfold Box.hit Box.value pencil plus
  dsimp only [Box.mul, Box.scale]
  ring

theorem center_minus (s p l k r : R) :
    (pencil s p 0 l k 0 0 0 0 r).value r = -(s*r^3) := by
  unfold Box.value pencil
  dsimp only [Box.mul, Box.scale]
  ring

theorem center_plus (s p l k r t : R) (hp : plus p r t = 0) :
    (pencil s p 0 l k 0 0 0 0 t).value r = s*t^3 := by
  unfold plus at hp
  unfold Box.value pencil
  dsimp only [Box.mul, Box.scale]
  linear_combination s*hp

theorem disc_identity {p r d : R} (hd : d^2 = p^2-8*p*r^2) (t : R) :
    (4*r*t-(p+d))*(4*r*t-(p-d)) = -(8*r)*plus p r t := by
  unfold plus
  linear_combination -hd

end SixLift
