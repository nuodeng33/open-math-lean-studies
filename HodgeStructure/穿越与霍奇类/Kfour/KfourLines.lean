import KfourModel

namespace Kfour
variable {K R : Type*} [AddCommGroup K] [CommRing R]

structure Stock (M : Model K R) where
  available : R → Prop
  zero : available 0
  plus {x y} : available x → available y → available (x+y)
  neg {x} : available x → available (-x)
  get {x} : available x → line M x

variable {M : Model K R} (S : Stock M) {x y z : R}

theorem h2 (h : S.available x) : image M 0 0 (2*x^2) 0 :=
  even (S.get h) (S.get (S.neg h)) (S.get S.zero)

theorem double_pair (hx : S.available x) (hy : S.available y) :
    image M 0 0 (4*(x*y)) 0 := by
  apply change (plus (h2 S (S.plus hx hy)) (times (-1) (plus (h2 S hx) (h2 S hy)))) <;>
    push_cast <;> ring

theorem h1 (h : S.available x) : image M 0 x (x^2) (x^3) :=
  shift (S.get h) (S.get S.zero)

theorem triple (hx : S.available x) (hy : S.available y) (hz : S.available z) :
    image M 0 0 0 (6*(x*y*z)) := by
  have a := plus (h1 S (S.plus (S.plus hx hy) hz))
      (plus (h1 S hx) (plus (h1 S hy) (h1 S hz)))
  have b := plus (h1 S (S.plus hx hy))
      (plus (h1 S (S.plus hx hz)) (h1 S (S.plus hy hz)))
  apply change (plus a (times (-1) b)) <;> push_cast <;> ring

end Kfour
