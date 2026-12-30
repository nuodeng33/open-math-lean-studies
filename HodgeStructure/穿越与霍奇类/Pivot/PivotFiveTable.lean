import PivotRecipe

namespace Pivot
variable {R k : Type*} [CommRing R] [CommRing k]
variable {P : Supply R} {π : R →+* k} {m l q c : R}

theorem residue_five (h : m=5*l) (hz : π 5=0) : π (2*m-15*q)=0 := by
  rw [h,show (15:R)=5*3 by ring]
  simp [hz]

theorem table_lift [IsDomain R] (h : sound P m 0 0) (g : (5:R) ≠ 0) (d : m=5*l)
    (hp : test π) (hz : π 5=0) (h2 : IsUnit (2:k)) (s : table P m l q c)
    {x y v r : R} (hj : P.hit x y v r) (hc : IsUnit r) : covers P m 0 0 := by
  obtain ⟨u,f,w⟩ := sign_rows d s
  exact five_case h g d hp (residue_five d hz) h2 u f w hj hc

theorem common_rank {r1 r2 r3 r4 e a : R} (h : 8*e=1)
    (h1 : r1=(1-25*a)*e) (h2 : r2= -20*a*e)
    (h3 : 2*r3=5) (h4 : r4=r1-r3*r2) : 8*r4=1+25*a := by
  rw [h4,h1,h2]
  linear_combination (1+25*a) * h + 80*a*e*h3

end Pivot
