import PivotLocal

namespace Pivot
variable {R k : Type*} [CommRing R] [CommRing k]

def graphPt (s t σ c e : k) : Pt k := ⟨e-s,e*c-t,σ⟩

theorem product {s t σ c e : k} (he : e^2=1) :
    ((graphPt s t σ c e).x+s) * ((graphPt s t σ c e).y+t)=c := by
  simp only [graphPt]
  linear_combination c * he

theorem chart {s t q a b r X Y : k} (hs : 5*s=b) (ht : 5*t=a)
    (hr : 5*r = 5*s*t-q) (h : X*Y=r) :
    q+a*(X-s)+b*(Y-t)+5*(X-s)*(Y-t)=0 := by
  rw [←hs,←ht]
  linear_combination hr + 5*h

theorem layout (s t z c d e : k) :
    det (diff (graphPt s t z c 1) (graphPt s t z c (-1)))
        (diff (graphPt s t (z+e) d 1) (graphPt s t (z+e) d (-1)))
        (diff (graphPt s t (z+e) d 1) (graphPt s t z c 1)) =
      4*(d-c)*e := by
  simp only [det,diff,graphPt]
  ring

theorem unit_change {c d e : k} (hd : 4*(d-c) = -1) (he : 8*e=1) :
    IsUnit (4*(d-c)*e) := by
  refine isUnit_iff_exists_inv.mpr ⟨-8,?_⟩
  rw [hd]
  linear_combination he

end Pivot
