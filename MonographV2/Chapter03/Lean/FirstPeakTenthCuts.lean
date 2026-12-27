import FirstPeakTenthSigns

/-! Algebraic elimination for the five pole regimes in the normalized odd tenth direction. The signed equations use the full free shifts. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
variable {K : Type} [Field K] [CharZero K]

structure Head (d f σ l g p j n : K) : Prop where
  active : σ≠0 ∨ l≠0 ∨ g≠0
  psi : 2*j+p=5*(σ+(6*d-5)*l)
  norm : 6*n= -3*(10*d-1)*σ-3*(30*d^2-50*d-3)*l-4*f*g
  product : p*j= -5*l*n

variable {d f σ l g p j n : K} (h : Head d f σ l g p j n)
include h

theorem nontrivial (a : l=0) (b : g=0) (r : p=0) (s : j=0) : False := by
  have v := h.psi
  rw [a,r,s] at v
  have z : σ=0 := by linear_combination -v/5
  exact h.active.elim (fun q => q z) (fun q => q.elim (fun e => e a) (fun e => e b))

theorem large_shift (sg : 45*d^2-30*d+47≠0) (a : σ=3*l) (b : g=0) (r : j=p) : False := by
  have q := h.psi
  have k := h.norm
  have u := h.product
  rw [a,r] at q
  rw [a,b] at k
  rw [r] at u
  have m : l≠0 := by
    intro z
    have z' : p=0 := by rw [z] at q;linear_combination q/3
    exact nontrivial h z b z' (r.trans z')
  have v : 3*p=10*(3*d-1)*l := by linear_combination q
  apply mul_ne_zero (by norm_num : (5:K)≠0) (mul_ne_zero sg (pow_ne_zero 2 m))
  linear_combination 9*u-(3*p+10*(3*d-1)*l)*v-15*l*k/2

theorem large_constant (sg : 15*d^2-3*d+4≠0) (b : g=0) (r : p=0) (s : j=0)
    (e : n=0) : False := by
  have q := h.psi
  have k := h.norm
  rw [r,s] at q
  rw [e,b] at k
  have m : l≠0 := fun z => nontrivial h z b r s
  apply mul_ne_zero sg m
  linear_combination -(10*d-1)*q/10-k/6

theorem large_quotient (x : K) (sg : 30*d^2+30*d*x-6*d+10*x^2-3*x+8≠0)
    (b : g=0) (r : p= -5*x*l) (s : j=p) (e : n=x*j) : False := by
  have q := h.psi
  have k := h.norm
  rw [s,r] at q
  rw [e,s,r,b] at k
  have m : l≠0 := by
    intro z
    apply nontrivial h z b
    · rw [r,z,mul_zero]
    rw [s,r,z,mul_zero]
  apply mul_ne_zero sg m
  linear_combination -(10*d-1)*q/5-k/3

theorem unit_constant (q : K) (a : -8=2*q*f) (b : l=2*q*g)
    (c : -5*l=2*q*j) (r : p=0) (e : -8*g+l*f-j+q*n=0) : False := by
  have nz : q≠0 := by intro z;rw [z] at a;norm_num at a
  have t : l=0 := by
    by_contra k
    have u := h.product
    rw [r,zero_mul] at u
    have m := (mul_eq_zero.mp u.symm).resolve_left (mul_ne_zero (by norm_num) k)
    rw [m] at e
    apply k
    linear_combination (8*b-l*a+c-2*q*e)/11
  have y : g=0 := (mul_eq_zero.mp (b.symm.trans t)).resolve_left (mul_ne_zero (by norm_num) nz)
  have l0 : j=0 := by
    rw [t,mul_zero] at c
    exact (mul_eq_zero.mp c.symm).resolve_left (mul_ne_zero (by norm_num) nz)
  exact nontrivial h t y r l0

theorem tiny_constant (a : l=0) (b : g= -8*σ/9) (m : j-p= -8*g/3) : False := by
  have z := h.product
  rw [a,mul_zero,zero_mul] at z
  have u : j+p/2=5*σ/2 := by
    have y := h.psi
    rw [a] at y
    linear_combination y/2
  obtain ⟨_,g',p',j'⟩ := joint b m u (mul_eq_zero.mp z)
  exact nontrivial h a g' p' j'

#print axioms nontrivial
#print axioms large_shift
#print axioms large_constant
#print axioms large_quotient
#print axioms unit_constant
#print axioms tiny_constant
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
