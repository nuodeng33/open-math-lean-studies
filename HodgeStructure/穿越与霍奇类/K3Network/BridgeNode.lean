import BridgeCharts

namespace KSBridge

variable {K : Type*} [CommRing K]

theorem node_defect (u v t r : K) (ht : t*r=1) :
    (v+t*u)*(v+r*u)=(u+v)^2+(t+r-2)*(u*v) := by
  calc
    _ = (u+v)^2+(t+r-2)*(u*v)+(t*r-1)*u^2 := by ring
    _ = _ := by rw [ht]; ring

theorem node_diagonal (u v t r x y m : K)
    (ht : t*r=1) (hd : (x^2+y^2)*m=1) (hz : u+v=x*y) :
    (y^2*m)^2 + ((v+t*u)*m)*((v+r*u)*m) - y^2*m =
      (t+r-2)*(u*v)*m^2 := by
  have hm := node_defect u v t r ht
  rw [hz] at hm
  calc
    _ = y^2*m*((x^2+y^2)*m-1) + ((v+t*u)*(v+r*u)-(x*y)^2)*m^2 := by ring
    _ = _ := by rw [hd,hm]; ring

theorem node_projection (u v t r x y m : K)
    (ht : t*r=1) (hd : (x^2+y^2)*m=1) (hz : u+v=x*y) (huv : u*v=0) :
    Seam (y^2*m) (x^2*m) ((v+t*u)*m) ((v+r*u)*m) := by
  have hm := node_defect u v t r ht
  rw [hz,huv,mul_zero,add_zero] at hm
  have hs : (v+t*u)*m*((v+r*u)*m)=(y^2*m*(x^2*m)) • (1:K) := by
    rw [smul_eq_mul,mul_one]
    calc
      _ = (v+t*u)*(v+r*u)*m^2 := by ring
      _ = _ := by rw [hm]; ring
  exact ⟨by rw [←add_mul,add_comm,hd],hs,(mul_comm _ _).trans hs⟩

theorem shift_center (a b s z c : K)
    (hf : a*b+s^2-(1-4*(b+c*a))*z^2=0) :
    (a+4*z^2)*(b+4*c*z^2)+s^2-(1+16*c*z^2)*z^2=0 := by
  calc
    _ = a*b+s^2-(1-4*(b+c*a))*z^2 := by ring
    _ = _ := hf

theorem split_center (a b s z c d : K)
    (hf : a*b+s^2-(1-4*(b+c*a))*z^2=0)
    (h : 1+16*c*z^2=d^2) :
    (a+4*z^2)*(b+4*c*z^2)+(s-d*z)*(s+d*z)=0 := by
  have h₀ := shift_center a b s z c hf
  rw [h] at h₀
  calc
    _ = (a+4*z^2)*(b+4*c*z^2)+s^2-d^2*z^2 := by ring
    _ = _ := h₀

end KSBridge
