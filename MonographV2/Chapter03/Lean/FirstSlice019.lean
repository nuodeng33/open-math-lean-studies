import FirstOpen019
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! For a univariate family of the five leading coordinates, x is
constant. Keep the denominator D as a polynomial. The three variables
u,s,r have at most one factor of D in their denominators and c has two.
The support check covers every term of the original six low rows. -/
namespace MultiplicationBudget.BReflection.TransferWide.System019.Cut
noncomputable section
open scoped Polynomial
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

structure Slice (K : Type) [Field K] where
  d : K
  x : K
  f : K
  h : K[X]
  v : K[X]

namespace Slice
variable {K : Type} [Field K]

abbrev ev (y : K) := Polynomial.evalRingHom y
theorem ev_const (y a : K) : ev y (Polynomial.C a) = a := by
  change Polynomial.eval y (Polynomial.C a) = a
  exact Polynomial.eval_C

def debit (j : ℕ) :=
  if j=9 then 2 else if j=5 ∨ j=7 ∨ j=8 then 1 else 0

def cost : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,j,k => debit j * (k%32) + cost n (j+1) (k/32)

def bounded (p : Terms) := p.all fun a => decide (cost 10 0 a.1 ≤ 3)

def homogenize (δ : K[X]) (s : ℕ → K[X]) : Terms → K[X]
  | [] => 0
  | (k,c)::p =>
      (δ ^ (3-cost 10 0 k)) * ((c:K[X])*evalMKey s 10 0 k) + homogenize δ s p

theorem eval_key (y : K) (s : ℕ → K[X]) :
    ∀ n j k, ev y (evalMKey s n j k) = evalMKey (ev y ∘ s) n j k
  | 0,_,_ => map_one _
  | n+1,j,k => by
    rw [evalMKey,evalMKey,map_mul,map_pow,eval_key y s n (j+1) (k/32)]
    rfl

theorem eval_poly (y : K) (s : ℕ → K[X]) (n : ℕ) :
    ∀ p : Terms, ev y (evalSPoly n s p) = evalSPoly n (ev y ∘ s) p
  | [] => map_zero _
  | (k,c)::p => by
    rw [evalSPoly,evalSPoly,map_add,map_mul,map_natCast,eval_key,eval_poly y s n p]

theorem eval_weighted_key (y δ : K) (s : ℕ → K[X]) (z : ℕ → K)
    (h : ∀ j, ev y (s j) = δ^debit j*z j) :
    ∀ n j k, ev y (evalMKey s n j k) = δ^cost n j k * evalMKey z n j k
  | 0,_,_ => by simp [evalMKey,cost]
  | n+1,j,k => by
    rw [evalMKey,evalMKey,map_mul,map_pow,h,eval_weighted_key y δ s z h n (j+1) (k/32),
      cost,mul_pow,←pow_mul,pow_add]
    ring

theorem eval_homogenize (y : K) (δ : K[X]) (s : ℕ → K[X]) (z : ℕ → K)
    (h : ∀ j, ev y (s j) = (ev y δ)^debit j*z j) :
    ∀ p : Terms, bounded p=true →
      ev y (homogenize δ s p) = (ev y δ)^3*evalSPoly 10 z p
  | [],_ => by simp [evalSPoly,homogenize]
  | (k,c)::p,hb => by
    simp only [bounded,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
    have he : (ev y δ)^(3-cost 10 0 k)*(ev y δ)^cost 10 0 k=(ev y δ)^3 := by
      rw [←pow_add,Nat.sub_add_cancel hb.1]
    rw [homogenize,evalSPoly,map_add,map_mul,map_pow,map_mul,map_natCast,
      eval_weighted_key y _ s z h,eval_homogenize y δ s z h p hb.2,mul_add]
    congr 1
    linear_combination (c:K)*evalMKey z 10 0 k*he

theorem support_q (i : Fin 3) : bounded (raw (5+i.val))=true := by
  fin_cases i <;> decide +kernel

theorem support_c (i : Fin 3) : bounded (raw (8+i.val))=true := by
  fin_cases i <;> decide +kernel

variable (a : Slice K)

def five (y : K) : Fin 5 → K := ![a.d,a.x,a.f,ev y a.h,ev y a.v]
def point (y : K) := fromFive (a.five y)

def base : ℕ → K[X]
  | 0 => Polynomial.C a.d
  | 1 => Polynomial.C a.x
  | 2 => Polynomial.C a.f
  | 3 => a.h
  | 4 => a.v
  | _ => 0

def den := 11*a.h+4*Polynomial.C a.d+8*Polynomial.C a.f+8*a.v+2*Polynomial.C a.x+7
def grad := 7*(11*a.h+4*Polynomial.C a.d+11*Polynomial.C a.x+7)
def starter (i : ℕ) := evalSPoly 5 a.base (baseTerms i)
def nu := -(a.starter 3+5*(a.starter 1+a.starter 2))
def ns := (a.starter 1*a.den+Polynomial.C a.f*a.nu)*Polynomial.C (a.x⁻¹)
def nr := (a.starter 2*a.den+a.v*a.nu)*Polynomial.C (a.x⁻¹)
def nc := (a.starter 4*a.den^2-4*Polynomial.C a.x*a.ns*a.den+2*a.ns*a.nr)*
  Polynomial.C ((9*a.x)⁻¹)

def lifted (t : K) : ℕ → K[X]
  | 5 => a.nu
  | 6 => Polynomial.C t
  | 7 => a.ns
  | 8 => a.nr
  | 9 => a.nc+a.den^2*a.grad*Polynomial.C t
  | j => a.base j

theorem eval_den (y : K) : ev y a.den = D (a.point y) := by
  simp only [den,map_add,map_mul,map_ofNat,ev_const]
  rfl

theorem eval_grad (y : K) : ev y a.grad = slope (a.point y) := by
  simp only [grad,map_add,map_mul,map_ofNat,ev_const]
  rfl

theorem eval_base (y : K) (i : ℕ) (hi : i<5) :
    ev y (a.base i)=a.point y i := by
  interval_cases i
  · exact ev_const y a.d
  · exact ev_const y a.x
  · exact ev_const y a.f
  · rfl
  · rfl

theorem eval_starter (y : K) (i : ℕ) : ev y (a.starter i)=low (a.point y) i := by
  rw [starter,eval_poly]
  exact agree_eval (d:=5) (x:=ev y ∘ a.base) (y:=a.point y) (a.eval_base y) _

theorem eval_nu (y : K) (hd : D (a.point y)≠0) :
    ev y a.nu=D (a.point y)*a.point y 5 := by
  have hu : a.point y 5=U (a.point y) := (fromFive_values (a.five y)).1
  rw [nu,map_neg,map_add,map_mul,map_ofNat,map_add,eval_starter,eval_starter,eval_starter,
    hu,U,mul_div_cancel₀ _ hd]
  rfl

theorem eval_ns (y : K) (hd : D (a.point y)≠0) :
    ev y a.ns=D (a.point y)*a.point y 7 := by
  let z := a.point y
  have hu : z 5=U z := (fromFive_values (a.five y)).1
  have hs : z 7=S z (U z) := (fromFive_values (a.five y)).2.1
  rw [←hu] at hs
  simp only [ns,map_mul,map_add,ev_const,eval_starter,eval_den,a.eval_nu y hd]
  change (low z 1*D z+z 2*(D z*z 5))*(z 1)⁻¹=D z*z 7
  rw [hs,S,div_eq_mul_inv]
  ring

theorem eval_nr (y : K) (hd : D (a.point y)≠0) :
    ev y a.nr=D (a.point y)*a.point y 8 := by
  let z := a.point y
  have hu : z 5=U z := (fromFive_values (a.five y)).1
  have hr : z 8=R z (U z) := (fromFive_values (a.five y)).2.2.1
  rw [←hu] at hr
  simp only [nr,map_mul,map_add,ev_const,eval_starter,eval_den,a.eval_nu y hd]
  change (low z 2*D z+z 4*(D z*z 5))*(z 1)⁻¹=D z*z 8
  rw [hr,R,div_eq_mul_inv]
  ring

theorem eval_nc (y : K) (hd : D (a.point y)≠0) :
    ev y a.nc=D (a.point y)^2*a.point y 9 := by
  let z := a.point y
  have hs : z 7=S z (U z) := (fromFive_values (a.five y)).2.1
  have hr : z 8=R z (U z) := (fromFive_values (a.five y)).2.2.1
  have hc : z 9=J z (U z) := (fromFive_values (a.five y)).2.2.2
  rw [J,←hs,←hr] at hc
  have ht : z 6=0 := rfl
  simp only [nc,map_mul,map_add,map_sub,map_pow,map_ofNat,ev_const,eval_starter,eval_den,
    a.eval_ns y hd,a.eval_nr y hd]
  change (low z 4*D z^2-4*z 1*(D z*z 7)*D z+2*(D z*z 7)*(D z*z 8))*(9*z 1)⁻¹=D z^2*z 9
  rw [hc,C,ht,div_eq_mul_inv]
  ring

theorem eval_lifted (y t : K) (hd : D (a.point y)≠0) (j : ℕ) :
    ev y (a.lifted t j) = (ev y a.den)^debit j *
      line (a.point y) (a.point y 9) (slope (a.point y)) t j := by
  rw [eval_den]
  by_cases large : 10 ≤ j
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le large
    rw [Nat.add_comm]
    change ev y 0 = D (a.point y)^debit (m+10) *
      line (a.point y) (a.point y 9) (slope (a.point y)) t (m+10)
    have h0 : a.point y (m+10)=0 := by
      unfold point fromFive back initialFive
      split_ifs <;> first | rfl | omega
    simp [line,h0,show m+10 ≠ 6 by omega,show m+10 ≠ 9 by omega]
  have hj : j≤9 := by omega
  interval_cases j
  · rw [show debit 0=0 by rfl,pow_zero,one_mul]; exact a.eval_base y 0 (by decide)
  · rw [show debit 1=0 by rfl,pow_zero,one_mul]; exact a.eval_base y 1 (by decide)
  · rw [show debit 2=0 by rfl,pow_zero,one_mul]; exact a.eval_base y 2 (by decide)
  · rw [show debit 3=0 by rfl,pow_zero,one_mul]; exact a.eval_base y 3 (by decide)
  · rw [show debit 4=0 by rfl,pow_zero,one_mul]; exact a.eval_base y 4 (by decide)
  · rw [show debit 5=1 by rfl,pow_one]; exact a.eval_nu y hd
  · rw [show debit 6=0 by rfl,pow_zero,one_mul]; exact ev_const y t
  · rw [show debit 7=1 by rfl,pow_one]; exact a.eval_ns y hd
  · rw [show debit 8=1 by rfl,pow_one]; exact a.eval_nr y hd
  · change ev y (a.nc+a.den^2*a.grad*Polynomial.C t)=D (a.point y)^2*(
      a.point y 9+slope (a.point y)*t)
    rw [map_add,map_mul,map_mul,map_pow,eval_nc _ _ hd,ev_const,eval_grad,eval_den]
    ring

def quad (i : Fin 3) (t : K) := homogenize a.den (a.lifted t) (raw (5+i.val))
def cube (i : Fin 3) (t : K) := homogenize a.den (a.lifted t) (raw (8+i.val))

theorem eval_quad (y : K) (hd : D (a.point y) ≠ 0) (i : Fin 3) (t : K) :
    ev y (a.quad i t) =
    D (a.point y)^3*qLine (a.point y) (a.point y 9) (slope (a.point y)) i t := by
  rw [quad,eval_homogenize y _ _ _ (a.eval_lifted y t hd) _ (support_q i),eval_den]
  rfl

theorem eval_cube (y : K) (hd : D (a.point y) ≠ 0) (i : Fin 3) (t : K) :
    ev y (a.cube i t) =
    D (a.point y)^3*cLine (a.point y) (a.point y 9) (slope (a.point y)) i t := by
  rw [cube,eval_homogenize y _ _ _ (a.eval_lifted y t hd) _ (support_c i),eval_den]
  rfl

#print axioms support_q
#print axioms support_c
#print axioms eval_homogenize
#print axioms eval_quad
#print axioms eval_cube
end Slice
end
end MultiplicationBudget.BReflection.TransferWide.System019.Cut
