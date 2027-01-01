import SixLiftBase

namespace SixLift
variable {R : Type*} [CommRing R]

theorem multiplier {s b g p φ L D : R} (hb : IsUnit b)
    (he : b = p-D*L) (hg : b*g = L) (hφ : φ*b = s^2*p) :
    s^2 * (1+g*D) = φ := by
  apply hb.mul_left_cancel
  linear_combination s^2 * he + s^2*D * hg - hφ

theorem pencil_det {s b g l k x y z u φ : R}
    (hφ : s^2 * (1+g*(z+u)) = φ) (t : R) :
    (pencil s b g l k x y z u t).det = -(φ * six l k x y z u t) := by
  unfold pencil
  dsimp only
  rw [Box.det_scale, Box.det_mul, Box.det_mul, Box.det_mul]
  unfold Box.det six
  dsimp only
  rw [← hφ]
  ring

set_option maxHeartbeats 800000 in
theorem pencil_tr {s b g l k x y z u p : R}
    (hl : l*k = 1) (hu : p*u = z*x*y)
    (he : b = p-(z+u)*level l k x y z) (hg : b*g = level l k x y z) (t : R) :
    (pencil s b g l k x y z u t).tr = 0 := by
  unfold level at he hg
  unfold Box.tr pencil
  dsimp only [Box.mul, Box.scale]
  linear_combination s*(t*(t-z)-u*(z+u))*hg - s*hu - s*u*he + s*(z-t)*x*y*hl

theorem pencil_root {s b g l k x y z u p φ : R}
    (hb : IsUnit b) (hl : l*k = 1) (hu : p*u = z*x*y)
    (he : b = p-(z+u)*level l k x y z) (hg : b*g = level l k x y z)
    (hφ : φ*b = s^2*p) {r t : R}
    (hv : (pencil s b g l k x y z u t).hit r = 0) :
    ((pencil s b g l k x y z u t).value r)^2 = φ * six l k x y z u t := by
  rw [Box.value_square _ _ (pencil_tr hl hu he hg t) hv,
      pencil_det (multiplier hb he hg hφ), neg_neg]

end SixLift
