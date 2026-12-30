import PivotParity

namespace Pivot

variable {R k : Type*} [CommRing R] [CommRing k] {π : R →+* k}
variable {ι : ℤ →+* R} {K j e b : ℤ} {P : Supply R} {m a d : R}

def line (P : Supply R) (m : R) : Prop :=
    ∀ v c, P.hit 1 0 v c → P.hit 0 0 m 0

theorem plane_lift (h : test π) (ht : π (ι 2)=0) (s : options K e b j)
    (p : axes P ι K j e) {u w : R} (v : P.hit 0 0 u w) (hw : IsUnit (π w)) :
    ∀ t, front P t := by
  obtain ⟨_,hk,hj⟩ := three_budgets K e b j s
  obtain ⟨i,l,q,r,t,f,x,y,hi,hl,hu,hv⟩ := p
  apply choose_axes h _ _ _ _ hu hv v hw
  · rw [step_read ht hk hj,map_one]
  · rw [step_read ht hk hj,even_lost ht hi]
  · rw [step_read ht hk hj,even_lost ht hl]
  · rw [step_read ht hk hj,map_one]

theorem via_tensor (h : sound P m a d) (g : ∀ t, front P t)
    (u : IsUnit (5:R)) (z : line P m) : covers P m a d := by
  obtain ⟨i,hi⟩ := g ⟨1,0,0⟩
  intro x y v c ok
  exact finish_unit h g u (z i 0 hi) ok

theorem two_case (h : sound P m a d) (u : IsUnit (5:R)) (z : line P m)
    (hp : test π) (ht : π (ι 2)=0) (s : options K e b j)
    (p : axes P ι K j e)
    {v c l V C : ℤ} (r1 : V+10*C=0) (r2 : 10*V+92*C=8)
    (r3 : 5*v+10*c=0) (r4 : 50*v+50*c=125*(2*V+10*C)+16*l)
    (g : P.hit 0 0 (ι v) (ι c)) : covers P m a d := by
  have t := odd_unit ht (parity_surface r1 r2 r3 r4).2
  intro x y w i ok
  exact via_tensor h (plane_lift hp ht s p g t) u z ok

end Pivot
