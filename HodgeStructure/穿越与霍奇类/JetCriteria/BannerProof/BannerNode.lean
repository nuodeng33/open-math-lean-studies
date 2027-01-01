import Mathlib.Tactic.Ring

namespace BannerNode

theorem obstruction (d : Int)
    (common delta : Int)
    (found : 8-(8-2*d)≤common)
    (cost : common≤delta) (genus : delta = 1+2*d-5) : False := by
  omega

theorem unstable (a b : Int)
    (sum : a+b=4) (unstable : 2<b) (root : 0≤2*a-b) : False := by
  omega

theorem twice (a b N : Int)
    (sum : a+b=4) (large : 2≤b) (root : 0≤2*a-b)
    (parameter : N ≤ a+b+4)
    (onto : 8≤N) :
    a=2 ∧ b=2 ∧ N=8 := by
  have hb : b≤2 := by
    apply Int.le_of_not_gt
    exact fun h => unstable a b sum h root
  omega

variable {R : Type*} [CommRing R]

theorem vanish (k h y x z t w : R)
    (theta : h+t*x+w*y=0)
    (ratio : x=y*z)
    (cone : k+t*z+w=0) : y*k-h=0 := by
  calc
    _ = y*(k+t*z+w)-(h+t*x+w*y) + t*(x-y*z) := by ring
    _ = 0 := by rw [theta,cone,ratio]; ring

theorem transform (u a b v c : R) :
    (u*a)*(v*a)-a*(b*a)*c = (u*v-b*c)*a^2 := by ring

end BannerNode