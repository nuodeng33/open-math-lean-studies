import PivotAxis

namespace Pivot
variable {R k : Type*} [CommRing R] [CommRing k] {P : Supply R}
variable {m a b : R} {π : R →+* k} {u v w : Pt R}

theorem straighten {s : R} (h : P.hit m 0 (m*s) 0)
    (g : P.hit 0 0 m 0) : P.hit m 0 0 0 := by
  apply rewrite_hit (take_out h (P.scale s g)) <;> ring

theorem unit_case (h : sound P m a b) (ua : IsUnit a)
    {s : R} (e : P.hit m 0 (m*s) 0) (f : P.hit 0 0 m 0)
    (l : test π) (hu : side P u) (hv : side P v) (hw : side P w)
    (q t c d : k) (hc : IsUnit c) (hd : IsUnit d)
    (u1 : reduce π u=⟨1,q,0⟩) (v1 : reduce π v=⟨0,t,c⟩)
    (w1 : reduce π w=⟨0,d,0⟩) : covers P m a b :=
  finish_side h (extend_rows l hu hv hw q t c d hc hd u1 v1 w1) ua (straighten e f)

theorem ordinary_case (h : sound P m a b) (f : IsUnit (5:R))
    (hz : P.hit 0 0 m 0) (l : test π)
    {s t z c d e : k} {i j r q : Pt R}
    (hd : 4*(d-c) = -1) (he : 8*e=1)
    (hi : reduce π i = graphPt s t z c 1)
    (hj : reduce π j = graphPt s t z c (-1))
    (hr : reduce π r = graphPt s t (z+e) d 1)
    (hq : reduce π q = graphPt s t (z+e) d (-1))
    (x1 : front P (diff i j)) (x2 : front P (diff r q)) (x3 : front P (diff r i)) :
    covers P m a b :=
  finish_unit h (front_full x1 x2 x3 (four_span l hd he hi hj hr hq)) f hz

end Pivot
