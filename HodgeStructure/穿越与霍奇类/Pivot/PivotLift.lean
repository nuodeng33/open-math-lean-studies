import PivotTwo

namespace Pivot
variable {R k : Type*} [CommRing R] [CommRing k]
variable {P : Supply R} {π : R →+* k} {m l q c : R}

theorem read_unit {t : R} (hp : test π) (hz : π 5=0)
    (ht : 8*t=1+25*m^2) : IsUnit t := by
  apply hp
  have eq : π 8*π t=1 := by
    rw [←map_mul,ht,show (25:R)=5*5 by ring]
    simp only [map_add,map_mul,map_one,hz,zero_mul,add_zero]
  exact isUnit_iff_exists_inv.mpr ⟨_,(mul_comm _ _).trans eq⟩

theorem slope_case [IsDomain R] (h : sound P m 0 0) (g : (5:R) ≠ 0)
    (d : m=5*l) (hp : test π) (hz : π 5=0) (h2 : IsUnit (2:k))
    (s : table P m l q c)
    {x y v r r₁ r₃ e : R} (hj : P.hit x y v r)
    (he : 8*e=1) (ha : r₁=(1-25*m^2)*e)
    (hc : c= -20*m^2*e) (hi : 2*r₃=5) (hr : r=r₁-r₃*c) :
    covers P m 0 0 := by
  have hu := read_unit hp hz (common_rank he ha hc hi hr)
  intro a b f t ok
  exact table_lift h g d hp hz h2 s hj hu ok

end Pivot
