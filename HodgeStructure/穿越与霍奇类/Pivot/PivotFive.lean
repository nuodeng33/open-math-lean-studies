import PivotCommon

namespace Pivot
variable {R k : Type*} [CommRing R] [CommRing k]
variable {P : Supply R} {π : R →+* k} {t m : R}

def pure (P : Supply R) := ∀ x y, P.hit x y 0 0

theorem two_signs (ht : IsUnit (2*(1-t^2))) (hu : P.hit 2 (2*t) 0 0)
    (hv : P.hit (2*t) 2 0 0) : pure P := by
  obtain ⟨k,hk⟩ := isUnit_iff_exists_inv.mp ht
  intro x y
  let a := k*(x-t*y)
  let b := k*(y-t*x)
  apply rewrite_hit (P.plus (P.scale a hu) (P.scale b hv))
  · unfold a b
    linear_combination x*hk
  · unfold a b
    linear_combination y*hk
  · ring
  · ring

theorem pair_det (h : test π) (ht : π t=0) (hu : IsUnit (2:k)) :
    IsUnit (2*(1-t^2)) := by
  apply h
  have n : π 2 = 2 := by rw [show (2:R) = 1+1 by ring,map_add,map_one]; ring
  simpa [ht,n] using hu

theorem isolate {x y v c : R} (h : pure P) (g : P.hit x y v c) : P.hit 0 0 v c := by
  apply rewrite_hit (take_out g (h x y)) <;> ring

theorem head {x y v c : R} (h : pure P) (g : P.hit x y v c)
    (hc : IsUnit c) : ∀ r, front P r := by
  obtain ⟨d,hd⟩ := isUnit_iff_exists_inv.mp hc
  intro r
  refine ⟨r.z*d*v,?_⟩
  apply rewrite_hit (P.plus (h r.x r.y) (P.scale (r.z*d) (isolate h g)))
  · ring
  · ring
  · ring
  · linear_combination r.z * hd

end Pivot
