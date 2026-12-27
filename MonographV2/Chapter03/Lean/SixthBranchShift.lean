import SixthBranchWeighted
import SixthBranchPrefix

/-! The monic section with a free prefix commutes with the specified
weight change. The two slots x and u are absent from this computation. -/
namespace MF25.ReflectionSixthPacket.Dilation
open Polynomial MultiplicationBudget MultiplicationBudget.OrderedB MultiplicationBudget.BRowBridge
open Source
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E] {ρ : E} (hρ : ρ≠0)

def scaledInputs (ρ : E) (w : RowInput E) : RowInput E :=
  ⟨ρ^2*w.a,ρ^3*w.b,ρ^4*w.d,ρ^6*w.f,ρ^7*w.g,0,ρ^8*w.t,0,ρ^12*w.c,ρ^10*w.s,ρ^11*w.r⟩

include hρ
omit [CharZero E] in
theorem start (w : RowInput E) : T0 (scaledInputs ρ w)=scale ρ 12 (T0 w) := by
  dsimp only [T0,scaledInputs]
  rw [add,add,add,top hρ,monomial hρ 12 10 (by decide),monomial hρ 12 9 (by decide),
    monomial hρ 12 8 (by decide)]

theorem fixL_scale {Y T : E[X]} (hy : Centered Y 32) (ht : Centered T 12)
    {j : ℕ} (hj : j≤12) (v : E) :
    fixL (scale ρ 32 Y) (scale ρ 12 T) j (ρ^(12-j)*v)=scale ρ 12 (fixL Y T j v) := by
  rw [fixL,(small hρ hy ht).2,exact_slot hρ 12 j hj,fixL,add,monomial hρ 12 j hj]
  have h : third (ρ^(12-j)*v-ρ^(12-j)*(lOf Y T).coeff j)=
      ρ^(12-j)*third (v-(lOf Y T).coeff j) := by unfold third;ring
  rw [h]

theorem fixP_scale {Y T : E[X]} (ht : Centered T 12)
    {j : ℕ} (hj : j≤12) (v : E) :
    fixP (scale ρ 32 Y) (scale ρ 12 T) j (ρ^(12-j)*v)=scale ρ 12 (fixP Y T j v) := by
  rw [fixP,(big hρ ht).2,exact_slot hρ 20 (8+j) (by omega),
    show 20-(8+j)=12-j by omega,fixP,add,monomial hρ 12 j hj]
  have h : half (ρ^(12-j)*(pOf Y T).coeff (8+j)-ρ^(12-j)*v)=
      ρ^(12-j)*half ((pOf Y T).coeff (8+j)-v) := by unfold half;ring
  rw [h]

theorem third_step {Y : E[X]} (hy : Centered Y 32) (w : RowInput E) :
    T3 (scale ρ 32 Y) (scaledInputs ρ w)=scale ρ 12 (T3 Y w) := by
  have one : T1 (scale ρ 32 Y) (scaledInputs ρ w)=scale ρ 12 (T1 Y w) := by
    rw [T1,start hρ]
    simpa only [mul_zero,T1] using fixL_scale hρ hy (T0_center w) (by decide : 7≤12) 0
  have two : T2 (scale ρ 32 Y) (scaledInputs ρ w)=scale ρ 12 (T2 Y w) := by
    rw [T2,one]
    exact fixL_scale hρ hy (T1_center Y w) (by decide : 6≤12) w.f
  rw [T3,two]
  exact fixL_scale hρ hy (T2_center Y w) (by decide : 5≤12) w.g

theorem section_prefix {Y : E[X]} (hy : Centered Y 32) (w : RowInput E) (P : E) :
    prefixT (scale ρ 32 Y) (scaledInputs ρ w) (ρ^9*P)=scale ρ 12 (prefixT Y w P) := by
  let T := T3 Y w
  let A := fixP Y T 3 P
  have ht : Centered T 12 := T3_center Y w
  have ha : Centered A 12 := fixP_center ht (by decide : 3<4) _
  have hb := fixP_center (Y:=Y) ha (by decide : 2<4) 0
  have e : fixP (scale ρ 32 Y) (scale ρ 12 T) 3 (ρ^9*P)=scale ρ 12 A :=
    fixP_scale hρ ht (by decide : 3≤12) P
  have f : fixP (scale ρ 32 Y) (scale ρ 12 A) 2 0=scale ρ 12 (fixP Y A 2 0) := by
    simpa only [mul_zero] using fixP_scale (Y:=Y) hρ ha (by decide : 2≤12) 0
  have g : (vOf (scale ρ 32 Y) (scale ρ 12 T)).coeff 6*(ρ^9*P) =
      ρ^(12-1)*((vOf Y T).coeff 6*P) := by
    rw [(big hρ ht).1,exact_slot hρ 8 6 (by decide)]
    ring
  dsimp only [prefixT]
  rw [third_step hρ hy,e,f,g]
  exact fixP_scale hρ hb (by decide : 1≤12) _

omit [CharZero E] in
theorem wbar_scale (V W : E[X]) :
    wbar (scale ρ 8 V) (scale ρ 4 W)=scale ρ 4 (wbar V W) := by
  have h (a : E) : scale ρ 4 (C a*X)=C (ρ^3*a)*X := by
    simpa only [pow_one] using monomial hρ 4 1 (by decide) a
  rw [wbar,wbar,add,add,top hρ,monomial hρ 4 2 (by decide),h,
    exact_slot hρ 8 6 (by decide),exact_slot hρ 4 2 (by decide),
    exact_slot hρ 8 5 (by decide),exact_slot hρ 4 1 (by decide),mul_sub,mul_sub]

omit [CharZero E] in
theorem d_scale (T W : E[X]) (t c s r : E) :
    dFactor (scale ρ 12 T) (scale ρ 4 W) (ρ^8*t) (ρ^12*c) (ρ^10*s) (ρ^11*r)=
      scale ρ 12 (dFactor T W t c s r) := by
  have e : scale ρ 12 (C r*X)=C (ρ^11*r)*X := by
    simpa only [pow_one] using monomial hρ 12 1 (by decide) r
  have a : scale ρ 12 (C t*W)=C (ρ^8*t)*scale ρ 4 W := times ρ 8 4 t W
  rw [dFactor,dFactor,add,add,add,add,a,monomial hρ 12 2 (by decide),e,constant]

#print axioms start
#print axioms third_step
#print axioms section_prefix
#print axioms wbar_scale
#print axioms d_scale
end
end MF25.ReflectionSixthPacket.Dilation
