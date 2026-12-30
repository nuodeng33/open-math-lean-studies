import PivotUnit

namespace Pivot
variable {R k : Type*} [CommRing R] [CommRing k] {P : Supply R}
variable {u v : Pt R} {π : R →+* k}

def plane (P : Supply R) (x y : R) := ∃ v c, P.hit x y v c

theorem axis_det (x y z w p q l : k) :
    det (⟨x,y,p⟩ : Pt k) ⟨z,w,q⟩ ⟨0,0,l⟩ = (x*w-y*z)*l := by
  simp [det]
  ring

theorem axis_full (h : test π) (hu : front P u) (hv : front P v)
    {t s : R} (hw : P.hit 0 0 s t) (e : IsUnit (π t))
    (ha : π u.x = 1) (hb : π u.y = 0) (hc : π v.x = 0) (hd : π v.y = 1) :
    ∀ t, front P t := by
  have hf : front P (⟨0,0,t⟩ : Pt R) := ⟨s,hw⟩
  apply front_full hu hv hf
  apply lift_full h
  simpa [reduce,axis_det,ha,hb,hc,hd] using e

theorem choose_axes (h : test π) (u v w z : R)
    (hu : plane P u v) (hv : plane P w z)
    {t s : R} (hw : P.hit 0 0 s t) (e : IsUnit (π t))
    (ha : π u = 1) (hb : π v = 0) (hc : π w = 0) (hd : π z = 1) :
    ∀ t, front P t := by
  obtain ⟨i,j,g⟩ := hu
  obtain ⟨l,m,f⟩ := hv
  exact axis_full (u:=⟨u,v,j⟩) (v:=⟨w,z,m⟩) h ⟨i,g⟩ ⟨l,f⟩ hw e ha hb hc hd

end Pivot
