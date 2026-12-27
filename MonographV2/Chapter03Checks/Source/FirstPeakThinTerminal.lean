import FirstPeakThinCert
import Mathlib.Tactic.LinearCombination

/-! Both endpoint systems for a sixth unit and a reciprocal quartic.
The additional equation is used only when the fifth direction is nonzero. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin
noncomputable section
set_option maxHeartbeats 7800000
set_option maxRecDepth 48000

variable {F : Type} [Field F] [CharZero F]
structure Face (u x q g z D K L P J N H : F) : Prop where
  hn : x≠0 ∨ q≠0
  hz : z=2*x*q
  hd : D=g+u*(x^2/8-z/24)
  hk : K=3*x+2*q
  hl : L=3*D*x+2*g*q+u*z*(3*K-6*x-q)/24
  hj : J= -P/2-5*u*K^3/1024
  he : N= -2*g/3
  hr : 5*u*K^3/1024+K*g+L+3*P/2-2*g*x-2*x*D-2*g*q/3-u*(K-x)*z/24=0
  hh : H=4*x^2*D-2*P*q+4*g*z/3-5*u*K^3*q/512+5*u*K^2*z/128-u*z^2/36
  hf : 2*D*x^2-2*g*z/3+u*z^2/216-P*q=0
  hu : P*J=H*N

def Extra (x g z D K L J N : F) : Prop :=
  g≠0 → ∃ e, J=e*N ∧
    (L-K*g)*z+x*(g-D)*e^2+5*K^2*z*e/128-z*e^3/24=0

variable {x q g z D K L P J N H : F}

theorem no_outer (a : Face 0 x q g z D K L P J N H) (ng : g≠0) : False := by
  have d : D=g := by simpa only [zero_mul,add_zero] using a.hd
  have l : L=3*g*x+2*g*q := by rw [a.hl,d,zero_mul,zero_mul,zero_div,add_zero]
  have pp : P= -4*g*x/3-20*g*q/9 := by
    have h := a.hr
    rw [l,d,a.hk] at h
    linear_combination 2*h/3
  have f := a.hf
  have t := a.hu
  rw [d,a.hz,pp] at f
  rw [a.hj,a.hh,a.he,d,a.hz,pp] at t
  have b : 9*x^2+10*q^2=0 := by
    apply (mul_eq_zero.mp (show g*(9*x^2+10*q^2)=0 by linear_combination 9*f/2)).resolve_left ng
  have c : 18*x^2+6*x*q+5*q^2=0 := by
    apply (mul_eq_zero.mp (show g^2*(18*x^2+6*x*q+5*q^2)=0 by
      linear_combination 81*t/8)).resolve_left (pow_ne_zero 2 ng)
  have q0 : q=0 := by
    by_contra zq
    have r := (mul_eq_zero.mp (show q*(2*x-5*q)=0 by
      linear_combination (c-2*b)/3)).resolve_left zq
    apply pow_ne_zero 2 zq
    linear_combination (4*b-9*(2*x+5*q)*r)/265
  have x0 : x=0 := sq_eq_zero_iff.mp (by rw [q0] at b;linear_combination b/9)
  exact a.hn.elim (fun u => u x0) (fun u => u q0)

theorem zero_q (a : Face 1 x 0 g z D K L P J N H) : False := by
  have xn := a.hn.resolve_right (fun h => h rfl)
  have z0 : z=0 := by rw [a.hz,mul_zero]
  have d0 : D=0 := by
    have p := a.hf
    rw [z0] at p
    exact (mul_eq_zero.mp (show D*x^2=0 by linear_combination p/2)).resolve_right (pow_ne_zero 2 xn)
  have g0 : g= -x^2/8 := by have y := a.hd;rw [d0,z0] at y;linear_combination -y
  have pp : P= -(789*x^3+6144*x*g)/4608 := by
    have t := a.hr
    rw [a.hl,a.hk,a.hd,z0] at t
    linear_combination 2*t/3
  have kill := a.hu
  rw [a.hj,a.hh,pp,a.he,a.hk,a.hd,z0,g0] at kill
  apply pow_ne_zero 6 xn
  linear_combination 2359296*kill/1393

omit [CharZero F] in
theorem extra_cleared (e : Extra x g z D K L J N) :
    g*((L-K*g)*z*N^3+x*(g-D)*J^2*N+5*K^2*z*J*N^2/128-z*J^3/24)=0 := by
  by_cases ng : g=0
  · rw [ng,zero_mul]
  obtain ⟨r,v,h⟩ := e ng
  rw [v]
  linear_combination g*N^3*h

theorem unit_q (a : Face 1 x q g z D K L P J N H) (nz : q≠0)
    (e : Extra x g z D K L J N) : False := by
  let b := x/q
  let t := g/q^2
  have x0 : x=q*b := (mul_div_cancel₀ _ nz).symm
  have g0 : g=q^2*t := (mul_div_cancel₀ _ (pow_ne_zero _ nz)).symm
  have z0 : z=q^2*h b := by rw [a.hz,x0,h];ring
  have k0 : K=q*k b := by rw [a.hk,x0,k];ring
  have d0 : D=q^2*d b t := by rw [a.hd,x0,g0,z0,d];ring
  have l0 : L=q^3*l b t := by rw [a.hl,g0,d0,x0,z0,k0,l];ring
  have p0 : P=q^3*p b t := by
    have y := a.hr
    rw [k0,l0,g0,d0,x0,z0] at y
    rw [p]
    linear_combination 2*y/3
  have j0 : J=q^3*j b t := by rw [a.hj,k0,p0,j];ring
  have n0 : N=q^2*n t := by rw [a.he,g0,n];ring
  have h0 : H=q^4*high b t := by rw [a.hh,x0,g0,z0,d0,p0,k0,high];ring
  apply excluded b t
  · have y := a.hf
    rw [d0,x0,g0,z0,p0] at y
    apply (mul_eq_zero.mp (show q^4*eq0 b t=0 by rw [eq0];linear_combination y)).resolve_left
      (pow_ne_zero _ nz)
  · have y := a.hu
    rw [p0,j0,h0,n0] at y
    apply (mul_eq_zero.mp (show q^6*eq1 b t=0 by rw [eq1];linear_combination y)).resolve_left
      (pow_ne_zero _ nz)
  have y := extra_cleared e
  rw [g0,z0,k0,l0,n0,j0,d0,x0] at y
  exact (mul_eq_zero.mp (show q^13*eq2 b t=0 by rw [eq2];linear_combination y)).resolve_left
    (pow_ne_zero _ nz)

theorem no_inner (a : Face 1 x q g z D K L P J N H) (e : Extra x g z D K L J N) : False := by
  by_cases q0 : q=0
  · subst q;exact zero_q a
  exact unit_q a q0 e

#print axioms no_outer
#print axioms zero_q
#print axioms extra_cleared
#print axioms unit_q
#print axioms no_inner
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin
