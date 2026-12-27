import SecondPoleLinkPeakExtraCriticalOdd1
import SecondPoleLinkPeakExtraFinalView1
import SecondPoleLinkPeakExtraCubicRemainder
import SecondPoleLinkPeakExtraEdge
import Mathlib.Tactic.FieldSimp

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]
open Front Upper

structure Chart (K : Type) [Field K] where
  μ : K
  x : Raw K
  X : K
  U : K
  D : K
  S : K
  Z : K
  H : K
  H₀ : K
  J : K
  o : K
  p : K
  V : K
  W : K
  b : K
  L : K
  T : K
  C₀ : K
  C₁ : K
  C₂ : K
  D₀ : K
  D₁ : K
  D₂ : K

structure Fixed (v : Valuation K Γ) (A F : Γ) (d : Chart K) : Prop where
  base : Narrow v (v d.μ) A F d.x
  x : v d.X<1
  r : v d.D≤1
  s : v d.S=A
  t : v d.Z=1
  eta : d.X*d.H=d.μ*(3*d.x.e)
  h : v d.H=v d.μ*A
  j : v d.J<A
  high : d.H*d.X^2=6*d.μ^2*d.H₀+6*d.μ*d.X*d.J
  mix : v (3*d.H₀-2*d.x.f*d.x.g)<A*F
  z : v d.V≤1
  w : v d.W≤1
  b : v d.b≤1
  l : v (d.μ*d.L)<1
  h₈ : v (d.μ^3*d.T)<A
  o : v (d.μ^3*d.o)<A^2
  p : v (d.μ^4*d.p)<A
  c₀ : v (d.μ^3*d.C₀)<A^2
  c₁ : v (d.μ^2*d.C₁)≤A
  c₂ : v (d.μ*d.C₂)≤A
  d₀ : v d.D₀=F^2
  d₁ : v d.D₁≤F
  d₂ : v d.D₂≤1
  row4 : d.μ^3*d.o-d.Z*(d.μ*d.H₀)+d.μ*d.S*d.x.e*d.W-
    d.Z^2*d.x.e+2*d.S*d.D=0
  row5 : d.μ^4*d.p-d.Z^2*d.x.g+d.Z^2*(2*d.D-d.μ*d.V*d.x.e)-d.b*d.S^2+
    2*d.μ*d.V*d.S*d.D-d.μ^2*d.S*(d.H₀-d.x.e*d.L)-d.D*(d.μ^3*d.T)+
    d.Z*d.μ^2*(-d.D₀-d.W*d.H₀+d.x.e*d.x.f)=0
  even : d.μ^3*d.C₀+d.X*(d.μ^2*d.C₁)+d.X^2*(d.μ*d.C₂)+d.X^3*(-8*d.x.a)+
    d.μ*d.x.f*d.U-d.X*d.S=0
  odd : d.μ^2*d.D₀+d.X*(d.μ*d.D₁)+d.X^2*d.D₂+d.X^3*(-8*d.x.b/d.μ)+
    d.x.g*d.U-d.X*d.D=0

namespace Fixed
variable {v : Valuation K Γ} {A F : Γ} {d : Chart K} (h : Fixed v A F d)
include h

theorem v2 : v 2=1 := by simpa using h.base.nat 2 (by decide)
theorem v3 : v 3=1 := by simpa using h.base.nat 3 (by decide)
theorem v6 : v 6=1 := by simpa using h.base.nat 6 (by decide)
theorem v8 : v 8=1 := by simpa using h.base.nat 8 (by decide)
theorem x_limit : v (d.μ*d.H₀)<A*max A (v d.X) := by
  let r := max A (v d.X)
  have dx : v d.X≤r := le_max_right _ _
  have h₀ : v (d.H*d.X^2)<v d.μ*(A*r) := by
    rw [map_mul,map_pow,h.h,←mul_assoc (v d.μ) A r]
    apply mul_lt_mul_of_pos_left _ (mul_pos h.base.p h.base.ap)
    rw [sq]
    exact (mul_le_mul_of_nonneg_right dx zero_le).trans_lt
      (mul_lt_of_lt_one_right (h.base.ap.trans_le (le_max_left _ _)) h.x)
  have h₁ : v (6*d.μ*d.X*d.J)<v d.μ*(A*r) := by
    rw [map_mul,map_mul,map_mul,h.v6,one_mul,mul_assoc,mul_comm (v d.X)]
    apply mul_lt_mul_of_pos_left _ h.base.p
    exact (mul_le_mul_of_nonneg_left dx zero_le).trans_lt
      (mul_lt_mul_of_pos_right h.j (h.base.ap.trans_le (le_max_left _ _)))
  have k := v.map_sub_lt h₀ h₁
  rw [h.high,add_sub_cancel_right,show 6*d.μ^2*d.H₀=6*(d.μ*(d.μ*d.H₀)) by ring,
    map_mul,h.v6,one_mul,map_mul] at k
  exact (mul_lt_mul_iff_right₀ h.base.p).mp k

theorem g_limit : v d.x.g<max A (v d.X) := by
  let r := max A (v d.X)
  have k : v (d.μ*(3*d.H₀-2*d.x.f*d.x.g))<A*r := by
    rw [map_mul]
    refine (mul_lt_mul_of_pos_left h.mix h.base.p).trans_le ?_
    rw [mul_left_comm,←h.base.af]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le
  have a : v (3*(d.μ*d.H₀))<A*r := by rw [map_mul,h.v3,one_mul];exact h.x_limit
  have b := v.map_sub_lt a k
  rw [show 3*(d.μ*d.H₀)-d.μ*(3*d.H₀-2*d.x.f*d.x.g)=2*((d.μ*d.x.f)*d.x.g) by ring,
    map_mul,h.v2,one_mul,map_mul,map_mul,h.base.raw,←h.base.af] at b
  exact (mul_lt_mul_iff_right₀ h.base.ap).mp b

#print axioms v2
#print axioms v3
#print axioms v6
#print axioms v8
#print axioms x_limit
#print axioms g_limit
end Fixed
#print axioms Chart
#print axioms Fixed
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]
open Front Upper

namespace Fixed
variable {v : Valuation K Γ} {A F : Γ} {d : Chart K} (h : Fixed v A F d)
include h

theorem main_term : v (d.μ^2*d.D₀)=A^2 := by
  rw [map_mul,map_pow,h.d₀,←mul_pow,h.base.af]

theorem r_limit : v d.D<max A (v d.X) := by
  let r := max A (v d.X)
  let m := d.μ
  let Z := d.Z
  let S := d.S
  let e := d.x.e
  have dr : A≤r := le_max_left _ _
  have sm : r<1 := max_lt h.base.a h.x
  have sqA : A^2<r := by
    rw [sq]
    exact (mul_lt_of_lt_one_right h.base.ap h.base.a).trans_le dr
  have left (x y : K) (hx : v x≤1) (hy : v y<r) : v (x*y)<r := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hx).trans_lt hy
  have right (x y : K) (hx : v x<r) (hy : v y≤1) : v (x*y)<r := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le hy).trans_lt hx
  have first : v (Z^2*(m*d.V*e))<r := by
    apply left _ _ (by rw [map_pow,h.t,one_pow])
    rw [map_mul,map_mul]
    exact ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le h.z) zero_le).trans
      (mul_le_mul_of_nonneg_left h.base.e zero_le)).trans_lt
      ((mul_lt_of_lt_one_left h.base.ap h.base.m).trans_le dr)
  have second : v (d.b*S^2)<r :=
    left _ _ h.b (by rw [map_pow,h.s];exact sqA)
  have cross : v (2*m*d.V*S*d.D)<r := by
    apply right _ _ _ h.r
    rw [map_mul,map_mul,map_mul,h.v2,one_mul,h.s]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right zero_le h.z) zero_le).trans_lt
      ((mul_lt_of_lt_one_left h.base.ap h.base.m).trans_le dr)
  have ix : v (m*d.H₀)<r := h.x_limit.trans
    (mul_lt_of_lt_one_left (h.base.ap.trans_le dr) h.base.a)
  have f0 : v (m^2*d.H₀)<r := by rw [sq,mul_assoc];exact left _ _ h.base.m.le ix
  have h₀ : v (m^2*S*(d.H₀-e*d.L))<r := by
    rw [mul_right_comm (m^2),mul_sub]
    apply right _ _ _ (h.s.trans_le h.base.a.le)
    apply v.map_sub_lt f0
    rw [show m^2*(e*d.L)=m*((m*d.L)*e) by ring]
    apply left _ _ h.base.m.le
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left h.base.e zero_le).trans_lt
      ((mul_lt_of_lt_one_left h.base.ap h.l).trans_le dr)
  have h₁ : v (Z*m^2*(-d.D₀-d.W*d.H₀+e*d.x.f))<r := by
    rw [mul_assoc,mul_add (m^2),mul_sub]
    apply left _ _ h.t.le
    refine v.map_add_lt (v.map_sub_lt ?_ ?_) ?_
    · rw [mul_neg,v.map_neg,h.main_term];exact sqA
    · rw [mul_left_comm];exact left _ _ h.w f0
    rw [show m^2*(e*d.x.f)=m*(e*(m*d.x.f)) by ring]
    apply left _ _ h.base.m.le
    rw [map_mul,map_mul,h.base.raw,←h.base.af]
    exact (mul_le_mul_of_nonneg_right h.base.e zero_le).trans_lt (by rw [←sq];exact sqA)
  have h₂ := v.map_sub_lt
    (v.map_sub_lt (v.map_add_lt (v.map_sub_lt (v.map_add_lt (v.map_add_lt
      (v.map_sub_lt (h.p.trans_le dr)
        (left (Z^2) d.x.g (by rw [map_pow,h.t,one_pow]) h.g_limit))
      (show v (-(Z^2*(m*d.V*e)))<r by rw [v.map_neg];exact first))
      (show v (-(d.b*S^2))<r by rw [v.map_neg];exact second)) h₀) cross)
      (left d.D (m^3*d.T) h.r (h.h₈.trans_le dr)))
    (show v (-(Z*m^2*(-d.D₀-d.W*d.H₀+e*d.x.f)))<r by rw [v.map_neg];exact h₁)
  have ht : v (-(d.Z^2*(2*d.D)))<r := by
    convert h₂ using 2
    unfold m Z S e
    linear_combination -h.row5
  rwa [v.map_neg,map_mul,map_pow,h.t,one_pow,one_mul,map_mul,h.v2,one_mul] at ht

theorem x_small : v d.X<A := by
  let r := max A (v d.X)
  have small : v (d.μ*d.S*d.x.e*d.W)<A*r := by
    rw [map_mul,map_mul,map_mul,h.s]
    apply (mul_le_of_le_one_right zero_le h.w).trans_lt
    rw [mul_assoc]
    have a : v d.x.e≤r := h.base.e.trans (le_max_left _ _)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a zero_le) zero_le).trans_lt
      (mul_lt_of_lt_one_left (mul_pos h.base.ap (h.base.ap.trans_le (le_max_left _ _))) h.base.m)
  have y : v (d.Z*(d.μ*d.H₀))<A*r := by rw [map_mul,h.t,one_mul];exact h.x_limit
  have s : v (2*d.S*d.D)<A*r := by
    rw [map_mul,map_mul,h.v2,one_mul,h.s]
    exact mul_lt_mul_of_pos_left h.r_limit h.base.ap
  have o : v (d.μ^3*d.o)<A*r :=
    h.o.trans_le (by rw [sq];exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le)
  have e : v (d.Z^2*d.x.e)<A*r := by
    convert v.map_add_lt (v.map_add_lt (v.map_sub_lt o y) small) s using 2
    linear_combination -h.row4
  rw [map_mul,map_pow,h.t,one_pow,one_mul] at e
  have z := congrArg v h.eta
  rw [map_mul,h.h,map_mul,map_mul,h.v3,one_mul,mul_comm (v d.X),mul_assoc] at z
  have k := (mul_left_cancel₀ h.base.p.ne' z).trans_lt e
  have w : v d.X<r := (mul_lt_mul_iff_right₀ h.base.ap).mp k
  by_contra! p
  exact w.ne (max_eq_right p).symm

theorem g_small : v d.x.g<A := by
  have k := h.g_limit
  rwa [max_eq_left h.x_small.le] at k

theorem r_small : v d.D<A := by
  have k := h.r_limit
  rwa [max_eq_left h.x_small.le] at k

#print axioms main_term
#print axioms r_limit
#print axioms x_small
#print axioms g_small
#print axioms r_small
end Fixed
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]
open Front Upper

namespace Fixed
variable {v : Valuation K Γ} {A F : Γ} {d : Chart K} (h : Fixed v A F d)
include h

theorem pair_bound {x y : K} (a : v x<A) (b : v y≤A) : v (x*y)<A^2 := by
  rw [map_mul,sq]
  exact (mul_le_mul_of_nonneg_left b zero_le).trans_lt (mul_lt_mul_of_pos_right a h.base.ap)

theorem square_bound {x y : K} (a : v x<A) (b : v y≤1) : v (x^2*y)<A^2 := by
  rw [map_mul,map_pow]
  apply (mul_le_of_le_one_right zero_le b).trans_lt
  rw [sq,sq]
  exact (mul_le_mul_of_nonneg_left a.le zero_le).trans_lt (mul_lt_mul_of_pos_right a h.base.ap)

theorem even_limit : v d.U<A := by
  have second := h.pair_bound h.x_small h.c₁
  have third := h.square_bound h.x_small (h.c₂.trans h.base.a.le)
  have fourth : v (d.X^3*(-8*d.x.a))<A^2 := by
    rw [pow_succ d.X 2,mul_assoc]
    apply h.square_bound h.x_small
    rw [map_mul,map_mul,v.map_neg,h.v8,one_mul]
    exact (mul_le_of_le_one_left zero_le h.x.le).trans h.base.small_a
  have last := h.pair_bound h.x_small h.s.le
  have w : v (-(d.μ*d.x.f*d.U))<A^2 := by
    convert v.map_sub_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt h.c₀ second)
      third) fourth) last using 2
    linear_combination -h.even
  rw [v.map_neg,map_mul,map_mul,h.base.raw,←h.base.af,sq] at w
  exact (mul_lt_mul_iff_right₀ h.base.ap).mp w

theorem impossible : False := by
  have d₁ : v (d.μ*d.D₁)≤A := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left h.d₁ zero_le).trans_eq h.base.af.symm
  have d₃ : v (d.X^3*(-8*d.x.b/d.μ))<A^2 := by
    rw [pow_succ d.X 2,mul_assoc]
    apply h.square_bound h.x_small
    rw [map_mul,map_div₀,map_mul,v.map_neg,h.v8,one_mul]
    exact (mul_le_of_le_one_left zero_le h.x.le).trans ((div_le_one₀ h.base.p).mpr h.base.beta)
  have w : v (-(d.μ^2*d.D₀))<A^2 := by
    convert v.map_sub_lt (v.map_add_lt (v.map_add_lt (v.map_add_lt
      (h.pair_bound h.x_small d₁) (h.square_bound h.x_small h.d₂)) d₃)
      (h.pair_bound h.g_small h.even_limit.le)) (h.pair_bound h.x_small h.r_small.le) using 2
    linear_combination -h.odd
  rw [v.map_neg,h.main_term] at w
  exact (lt_irrefl _ w)

#print axioms pair_bound
#print axioms square_bound
#print axioms even_limit
#print axioms impossible
end Fixed
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]
open Front Upper

variable {v : Valuation K Γ} {M A F : Γ} {x : Raw K} {Y T V W P L : ℕ→K} {Q O : ℕ→K}

theorem Narrow.inputs (h : Narrow v M A F x) (k : Upper.Source x Y T V W P L)
    (hy : ∀ j, j≤30 → v (Y j)≤1) (ht : v (T 10)^3<F)
    (hd : v x.d^3≤F^2) :
    Inputs v F 1 x Y T V W P L := by
  let D : Γ := 1
  have a : v 2=1 := by simpa using h.nat 2 (by decide)
  have b : v 3=1 := by simpa using h.nat 3 (by decide)
  have c : v 8=1 := by simpa using h.nat 8 (by decide)
  have live : 0<D := zero_lt_one
  have step : 1≤D := le_rfl
  have m : v (x.y 29)^3≤D := pow_le_one₀ zero_le (h.y 29)
  have first : width F D 2=F := by simp [width]
  have second : width F D 3=D := by simp [width]
  have tg : v x.g^3<D*F^2 := by
    rw [show D=1 from rfl,one_mul]
    exact (pow_le_one₀ zero_le h.g).trans_lt (one_lt_pow₀ h.f (by decide))
  have te : v x.e^3<D*F^3 := by
    rw [show D=1 from rfl,one_mul]
    exact (pow_le_one₀ zero_le h.small_e).trans_lt (one_lt_pow₀ h.f (by decide))
  refine ⟨k,h.fp,live,a,b,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    by_cases e : j=29
    · subst j
      rw [ite_eq_left rfl,k.tag3]
      refine Trace.exactVal ?_ ?_
      · change 0<width F D 3
        rwa [second]
      change v (x.y 29)^3≤width F D 3
      rwa [second]
    rw [ite_eq_right e]
    exact Trace.real ((pow_le_one₀ zero_le (hy j hj)).trans_lt
      (width_le h.f step (by omega) (by omega)))
  · apply Trace.real
    rwa [first]
  · have t : Trace v F D 3 x.b 0 :=
      Trace.real ((pow_le_pow_left₀ zero_le h.beta 3).trans_lt ((pow_lt_one₀ zero_le h.m (by decide : (3:ℕ)≠0)).trans_eq second.symm))
    have j : Trace v F D 3 (3/8*x.y 29) (3/8*x.y 29) := by
      apply Trace.exactVal
      · rwa [second]
      rw [second,map_mul,map_div₀,b,c,div_one,one_mul]
      exact m
    rw [k.raw3]
    simpa only [add_zero] using j.add t
  · rw [k.raw4]
    change Trace v F D 4 x.d x.d
    apply Trace.exactVal
    · exact pow_pos h.fp 2
    exact hd
  · rw [k.l6]
    apply Trace.exactVal
    · exact pow_pos h.fp 3
    rw [h.raw]
    exact le_rfl
  · rw [k.l7]
    exact Trace.real tg
  rw [k.p9]
  exact Trace.real te

theorem strict_cube {r s : Γ} (e : r^3<s^3) : r<s := by
  by_contra! w
  exact e.not_ge (pow_le_pow_left₀ zero_le w 3)

theorem Narrow.leading [CharZero K] (h : Narrow v M A F x)
    (a : Inputs v F 1 x Y T V W P L) (y : v (x.y 29)=1) :
    v (Upper.d0 V P)=F^2 := by
  have p := (Final.viewC5 a).error
  have z : v (Final.termC5 V P-1/24*x.y 29*x.f^2)<F^2 := by
    apply strict_cube
    change _<1*F^6 at p
    rw [one_mul] at p
    rw [←pow_mul]
    exact p
  have m : v (1/24*x.y 29*x.f^2)=F^2 := by
    have v24 : v 24=1 := by simpa using h.nat 24 (by decide)
    rw [map_mul,map_mul,map_div₀,map_one,v24,div_one,y,one_mul,one_mul,map_pow,h.raw]
  have o : v (P 11*V 2)<F^2 := by
    have g : v (V 2)^3≤F^3 := a.v6.bound
    have w : v (V 2)≤F := by
      by_contra! w
      exact g.not_gt (pow_lt_pow_left₀ w zero_le (by decide))
    rw [map_mul,a.source.p9]
    exact ((mul_le_of_le_one_left zero_le h.small_e).trans w).trans_lt
      (by rw [sq];exact lt_mul_of_one_lt_right h.fp h.f)
  have j := v.map_add_lt z o
  rw [show Final.termC5 V P-1/24*x.y 29*x.f^2+P 11*V 2=
      -Upper.d0 V P-1/24*x.y 29*x.f^2 by unfold Final.termC5 Upper.d0;ring] at j
  have sum := v.map_add_eq_of_lt_right (j.trans_eq m.symm)
  rw [sub_add_cancel,v.map_neg,m] at sum
  exact sum

#print axioms Narrow.inputs
#print axioms strict_cube
#print axioms Narrow.leading
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]
open Front Upper

variable {v : Valuation K Γ} {μ : K} {A F : Γ} {x : Raw K} {Y T V W P L Q O : ℕ→K}

theorem Narrow.error_bounds [CharZero K] (h : Narrow v (v μ) A F x)
    (a : Inputs v F 1 x Y T V W P L) (l : Relation Y T Q O) :
    v (μ^3*O 11)<A^2 ∧ v (μ^4*O 9)<A ∧
    v (μ^3*P 8)<A ∧ v (μ^3*Upper.c0 V P)<A^2 := by
  have b := (l.o21 a).bound
  have c := (l.o23 a).bound
  have e := a.p12.bound
  have k := (Final.viewC6 a).bound
  change v (O 11)^3≤1*F^9 at b
  change v (O 9)^3≤1*F^10 at c
  change v (P 8)^3≤F^6 at e
  change v (Final.termC6 V P)^3≤F^7 at k
  rw [one_mul] at b c
  have m := h.m
  have z : v μ^3*F^2<1 := by
    rw [show v μ^3*F^2=v μ*(v μ*F)^2 by simp only [pow_succ,pow_zero];ac_rfl,←h.af]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le h.a.le)).trans_lt h.m
  refine ⟨?_,?_,?_,?_⟩
  · apply strict_cube
    rw [map_mul,map_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left b zero_le).trans_lt ?_
    rw [show (v μ^3)^3*F^9=(v μ*F)^9 by rw [←pow_mul,mul_pow],←h.af,←pow_mul]
    rw [show A^9=A^(2*3)*A^3 by rw [←pow_add]]
    exact mul_lt_of_lt_one_right (pow_pos h.ap _) (pow_lt_one₀ zero_le h.a (by decide))
  · apply strict_cube
    rw [map_mul,map_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left c zero_le).trans_lt ?_
    rw [show (v μ^4)^3*F^10=(v μ*F)^3*(v μ*F)^7*(v μ)^2 by
      simp only [pow_succ,pow_zero];ac_rfl,←h.af]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le m.le)).trans_lt
      (mul_lt_of_lt_one_right (pow_pos h.ap 3) (pow_lt_one₀ zero_le h.a (by decide)))
  · apply strict_cube
    rw [map_mul,map_pow,mul_pow]
    refine (mul_le_mul_of_nonneg_left e zero_le).trans_lt ?_
    rw [show (v μ^3)^3*F^6=(v μ*F)^3*(v μ*F)^3*(v μ)^3 by
      simp only [pow_succ,pow_zero];ac_rfl,←h.af]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le m.le)).trans_lt
      (mul_lt_of_lt_one_right (pow_pos h.ap 3) (pow_lt_one₀ zero_le h.a (by decide)))
  have ck : c0 V P= -Final.termC6 V P := by unfold c0 Final.termC6; ring
  apply strict_cube
  rw [ck,map_mul,map_pow,mul_pow,v.map_neg]
  refine (mul_le_mul_of_nonneg_left k zero_le).trans_lt ?_
  rw [show (v μ^3)^3*F^7=((v μ*F)^2)^3*(v μ^3*F) by
    simp only [pow_succ,pow_zero];ac_rfl,←h.af]
  apply mul_lt_of_lt_one_right (pow_pos (pow_pos h.ap _) _)
  exact (mul_le_mul_of_nonneg_left (le_self_pow₀ h.f.le (by decide : (2:ℕ)≠0)) zero_le).trans_lt z

theorem Narrow.small_outputs [CharZero K] (h : Narrow v (v μ) A F x)
    (k : Upper.Source x Y T V W P L) (b : Upper.Bounds v μ A (v μ) x)
    (q : v (x.y 25-7*x.y 29*x.y 28/8)=1) :
    v (W 2)≤1 ∧ v (V 6)≤1 ∧ v (W 1)≤1 ∧
      v (μ*c2 V W L)≤A ∧ v (d2 V W L)≤1 := by
  have n₂ : v 2=1 := by simpa using h.nat 2 (by decide)
  have n₃ : v 3=1 := by simpa using h.nat 3 (by decide)
  have n₄ : v 4=1 := by simpa using h.nat 4 (by decide)
  have n₅ : v 5=1 := by simpa using h.nat 5 (by decide)
  have n₈ : v 8=1 := by simpa using h.nat 8 (by decide)
  have n₂₀ : v 20=1 := by simpa using h.nat 20 (by decide)
  have t := (mul_le_of_le_one_left zero_le (h.y 30)).trans h.small_z
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [k.solveW2]
    apply v.map_add_le
    · rw [map_mul,map_mul,map_div₀,map_one,n₈,div_one,one_mul];exact t
    rw [map_mul,n₃,one_mul];exact h.small_a
  · rw [k.solveV2]
    apply v.map_sub_le
    · rw [map_mul,map_mul,map_div₀,map_one,n₄,div_one,one_mul];exact t
    rw [map_mul,n₂,one_mul];exact h.small_a
  · rw [k.solveW3]
    apply v.map_add_le
    · rw [map_mul,map_div₀,map_one,n₈,div_one,one_mul];exact h.y _
    rw [map_mul,n₃,one_mul];exact h.small_b
  · have d : v (μ*(c2 V W L-5*x.f/3))≤A := by
      have p := b.decays_c2 k
      unfold Decays at p
      rw [pow_one] at p
      exact p.le
    have a : v (μ*(5*x.f/3))≤A := by
      rw [map_mul,map_div₀,map_mul,n₃,n₅,one_mul,div_one,h.raw,←h.af]
    have p := v.map_add_le d a
    rwa [←mul_add,sub_add_cancel] at p
  have a : v (5*x.g/3-20*(-x.y 29/8)*x.a^2-(x.y 25-7*x.y 29*x.y 28/8)/3)≤1 := by
    apply v.map_sub_le
    · apply v.map_sub_le
      · rw [map_div₀,map_mul,n₃,n₅,one_mul,div_one];exact h.g
      rw [map_mul,map_mul,n₂₀,one_mul,map_div₀,n₈,div_one,v.map_neg,map_pow]
      exact (mul_le_of_le_one_left zero_le (h.y 29)).trans (pow_le_one₀ zero_le h.small_a)
    rw [map_div₀,q,n₃,div_one]
  have l := b.decays_d2 k
  unfold Decays at l
  rw [pow_one,map_mul] at l
  have p := (mul_lt_mul_iff_right₀ h.p).mp (l.trans_eq (mul_one _).symm)
  have e := v.map_add_le p.le a
  rwa [sub_add_cancel] at e

#print axioms Narrow.error_bounds
#print axioms Narrow.small_outputs
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]
open Front Upper

def chart (x : Raw K) (μ t s r X U H H₀ J : K) (_T V W P L O : ℕ→K) : Chart K :=
  ⟨μ,x,μ*X,μ^2*U,μ*r,μ^2*s,μ^2*t,H,H₀,J,O 11,O 9,V 6,W 2,W 1,V 6*W 2+W 0,
   P 8,c0 V P,c1 V W L,c2 V W L,d0 V P,d1 V W P L,d2 V W L⟩

theorem row5_transfer [CharZero K] (x : Raw K) (μ t s r H₀ : K) (T V W P L O : ℕ→K)
    (m : O 9-t^2*x.g+μ*t^2*(2*r-V 6*x.e)-(3*x.b+x.y 29/8)*s^2+2*V 6*s*r-
      s*(H₀-x.e*(V 6*W 2+W 0))-r*P 8+t*(-d0 V P-W 2*H₀+x.e*x.f)=0)
    (w : W 1=1/8*x.y 29+3*x.b) :
    let d := chart x μ t s r 0 0 0 H₀ 0 T V W P L O
    d.μ^4*d.p-d.Z^2*d.x.g+d.Z^2*(2*d.D-d.μ*d.V*d.x.e)-d.b*d.S^2+
    2*d.μ*d.V*d.S*d.D-d.μ^2*d.S*(d.H₀-d.x.e*d.L)-d.D*(d.μ^3*d.T)+
    d.Z*d.μ^2*(-d.D₀-d.W*d.H₀+d.x.e*d.x.f)=0 := by
  dsimp only [chart]
  rw [w]
  linear_combination μ^4*m

theorem row4_transfer (x : Raw K) (μ t s r o H₀ W : K)
    (m : o-t*H₀+s*x.e*W-μ*t^2*x.e+2*s*r=0) :
    μ^3*o-μ^2*t*(μ*H₀)+μ*(μ^2*s)*x.e*W-(μ^2*t)^2*x.e+2*(μ^2*s)*(μ*r)=0 := by
  linear_combination μ^3*m

theorem even_transfer (x : Raw K) (μ s X U a b c : K)
    (m : a+X*b+X^2*c+X^3*(-8*x.a)+x.f*U-X*s=0) :
    μ^3*a+μ*X*(μ^2*b)+(μ*X)^2*(μ*c)+(μ*X)^3*(-8*x.a)+
      μ*x.f*(μ^2*U)-μ*X*(μ^2*s)=0 := by
  linear_combination μ^3*m

theorem odd_transfer (x : Raw K) (μ r X U a b c : K) (_n : μ≠0)
    (m : a+X*b+X^2*c+X^3*(-8*x.b)+x.g*U-X*r=0) :
    μ^2*a+μ*X*(μ*b)+(μ*X)^2*c+(μ*X)^3*(-8*x.b/μ)+
      x.g*(μ^2*U)-μ*X*(μ*r)=0 := by
  linear_combination (norm := (field_simp;ring)) μ^2*m

#print axioms chart
#print axioms row5_transfer
#print axioms row4_transfer
#print axioms even_transfer
#print axioms odd_transfer
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 19000
variable {K Γ R : Type} [Field K] [LinearOrderedCommGroupWithZero Γ] [CommRing R]
open Front Upper

theorem no_lift [CharZero K] (v : Valuation K Γ) (A F : Γ) (x : Raw K)
    (μ t s r X U H H₀ J : K) (Y T V W P L Q O : ℕ→K)
    (a : Narrow v (v μ) A F x)
    (src : Upper.Source x Y T V W P L) (l : Relation Y T Q O)
    (h : Upper.Bounds v μ A (v μ) x)
    (tags : ∀ j, j≤30 → v (Y j)≤1) (ht : v (T 10)^3<F)
    (hd : v x.d^3≤F^2) (y : v (x.y 29)=1)
    (q : v (x.y 25-7*x.y 29*x.y 28/8)=1)
    (u : v (μ*X)<1) (o : v (μ*r)≤1) (z : v (μ^2*s)=A) (z₀ : v (μ^2*t)=1)
    (e : X*H=3*x.e) (hH : v H=v μ*A) (hj : v J<A)
    (top : H*X^2=6*H₀+6*X*J)
    (mix : 3*H₀-2*x.f*x.g=3*Window.Source.reduced ⟨x.a,x.b,x.d,x.z,x.y⟩)
    (four : O 11-t*H₀+s*x.e*W 2-μ*t^2*x.e+2*s*r=0)
    (five : O 9-t^2*x.g+μ*t^2*(2*r-V 6*x.e)-(3*x.b+x.y 29/8)*s^2+2*V 6*s*r-
      s*(H₀-x.e*(V 6*W 2+W 0))-r*P 8+t*(-d0 V P-W 2*H₀+x.e*x.f)=0)
    (even : c0 V P+X*c1 V W L+X^2*c2 V W L+X^3*(-8*x.a)+x.f*U-X*s=0)
    (odd : d0 V P+X*d1 V W P L+X^2*d2 V W L+X^3*(-8*x.b)+x.g*U-X*r=0) : False := by
  have h0 := a.inputs src tags ht hd
  have h3 : v 3=1 := by simpa using a.nat 3 (by decide)
  have low : v (3*H₀-2*x.f*x.g)<A*F := by
    rw [mix,map_mul,h3,one_mul]
    exact a.mixed
  obtain ⟨s₀,s₁,s₂,s₃⟩ := a.error_bounds h0 l
  obtain ⟨w₂,v₆,w₁,v₂,q₂⟩ := a.small_outputs src h q
  have d₀ := a.leading h0 y
  have d₁ : v (d1 V W P L)≤F := le_of_lt (a.odd src)
  have c₁ : v (μ^2*c1 V W L)≤A := le_of_lt (h.decays_c1 src)
  have hh : v μ^3*F^2<1 := by
    rw [show v μ^3*F^2=v μ*(v μ*F)^2 by simp only [pow_succ,pow_zero];ac_rfl,←a.af]
    exact (mul_le_of_le_one_right zero_le (pow_le_one₀ zero_le a.a.le)).trans_lt a.m
  have hL : v (μ*(V 6*W 2+W 0))<1 :=
    weights4 hh ((h0.v2.mul h0.w2 (by decide)).add h0.w4)
  have k : Fixed v A F (chart x μ t s r X U H H₀ J T V W P L O) := by
    refine ⟨a,u,o,z,z₀,?_,hH,hj,?_,low,v₆,w₂,w₁,hL,s₂,s₀,s₁,s₃,c₁,v₂,d₀,d₁,q₂,
      row4_transfer x μ t s r _ _ _ four,row5_transfer x μ t s r H₀ T V W P L O five src.solveW3,
      even_transfer x μ s X U _ _ _ even,odd_transfer x μ r X U _ _ _
        ((_root_.map_ne_zero v).mp a.p.ne') odd⟩
    · change μ*X*H=μ*(3*x.e)
      rw [mul_assoc,e]
    change H*(μ*X)^2=6*μ^2*H₀+6*μ*(μ*X)*J
    linear_combination μ^2*top
  exact k.impossible

#print axioms no_lift
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Critical
