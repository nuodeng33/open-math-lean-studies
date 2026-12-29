module

public import RankCompetition.TR05.JetMoments

/-!
A polynomial differentiation identity for the moving coefficient functional.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial

theorem extract_C (q : ℕ) (z s a : ℝ) (p : ℝ[X]) :
    extractAt q z s (C a * p) = a * extractAt q z s p := by
  rw [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

theorem through_powers {A B : ℝ[X] →ₗ[ℝ] ℝ}
    (h : ∀ n : ℕ, A (X^n) = B (X^n)) : A = B := by
  refine LinearMap.ext fun p => ?_
  induction p using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add,map_add,hf,hg]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,← Polynomial.smul_eq_C_mul,map_smul,map_smul,h]

theorem extract_base (q : ℕ) (z : ℝ) (p : ℝ[X]) :
    extractAt (q+1) z 0 p = p.coeff q := by
  suffices h : extractAt (q+1) z 0 = lcoeff ℝ q by rw [h,lcoeff_apply]
  refine through_powers fun n => ?_
  rw [extract_pow,moment_base,lcoeff_apply,coeff_X_pow]
  simp

def residueStep (q : ℕ) (z s : ℝ) (f : ℝ[X]) :=
  (X-C z)*(X+C s)*derivative f + (C (2-q:ℝ)*X + C ((1-q:ℝ)*(s-z)))*f

theorem residue_power (q n : ℕ) (z s : ℝ) :
    extractAt q z s (residueStep q z s (X^n)) = 0 := by
  suffices he : residueStep q z s (X^n) =
      C ((n:ℝ)+2-q) * X^(n+1) - C ((z-s)*(n+1-(q:ℝ)))*X^n -
      C ((n:ℝ)*z*s)*X^(n-1) by
    rw [he,map_sub,map_sub,extract_C,extract_C,extract_C,extract_pow,extract_pow,extract_pow,
      moment_rec]
    ring
  unfold residueStep
  cases n with
  | zero => simp [sub_mul]; ring
  | succ n =>
    rw [derivative_X_pow,Nat.succ_sub_one,Nat.cast_succ]
    simp only [map_sub,map_add,map_mul,map_one,map_ofNat,pow_succ]
    ring

theorem residue (q : ℕ) (z s : ℝ) (f : ℝ[X]) :
    extractAt q z s (residueStep q z s f) = 0 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    have he : residueStep q z s (f+g) = residueStep q z s f + residueStep q z s g := by
      simp only [residueStep,map_add,mul_add]
      abel
    rw [he,map_add,hf,hg,zero_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    have he : residueStep q z s (C a * X^n) = C a * residueStep q z s (X^n) := by
      rw [residueStep,derivative_C_mul,residueStep]
      ring
    rw [he,extract_C,residue_power,mul_zero]

private theorem leibniz (n : ℕ) (p : ℝ[X]) (hp : derivative p = 1) :
    p * derivative (p^n) = C (n:ℝ)*p^n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [derivative_pow,hp,Nat.succ_sub_one,pow_succ]
    ring

theorem shifted_zero (a b j : ℕ) (z s : ℝ) (hc : (a+1:ℝ)*z = b*s) :
    extractAt (a+1+b) z s ((X-C z)^(a+1)*(X+C s)^(b+j)) = 0 := by
  let p := X-C z
  let t := X+C s
  let q := a+1+b
  have h₁ : p * derivative (p^a) = C (a:ℝ)*p^a := leibniz _ _ (by simp [p])
  have h₂ : t * derivative (t^(b+j)) = C ((b+j:ℕ):ℝ)*t^(b+j) := leibniz _ _ (by simp [t])
  have hc' : C ((a+1:ℝ)*z) = C ((b:ℝ)*s) := congrArg C hc
  simp only [map_add,map_mul,map_one] at hc'
  have he : residueStep q z s (p^a * t^(b+j)) =
      C (j+1:ℝ)*(p^(a+1)*t^(b+j)) := by
    have ee : t * C (a:ℝ) + p * C ((b+j:ℕ):ℝ) +
        (C (2-q:ℝ)*X + C ((1-q:ℝ)*(s-z))) = C (j+1:ℝ) * p := by
      dsimp only [p,t,q]
      simp only [Nat.cast_add,Nat.cast_one,map_add,map_sub,map_mul,map_one,map_ofNat]
      linear_combination hc'
    unfold residueStep
    change p * t * derivative (p^a * t^(b+j)) + _ = _
    rw [derivative_mul]
    calc
      _ = t * (p * derivative (p^a)) * t^(b+j) + p * p^a * (t * derivative (t^(b+j))) +
          (C (2-q:ℝ)*X + C ((1-q:ℝ)*(s-z))) * (p^a * t^(b+j)) := by ring
      _ = (t * C (a:ℝ) + p * C ((b+j:ℕ):ℝ) +
          (C (2-q:ℝ)*X + C ((1-q:ℝ)*(s-z)))) * (p^a * t^(b+j)) := by rw [h₁,h₂]; ring
      _ = _ := by rw [ee,pow_succ p];ring
  have hw := residue q z s (p^a * t^(b+j))
  rw [he,extract_C] at hw
  exact (mul_eq_zero.mp hw).resolve_left (by positivity)

end RankCompetition.TR05.Jet
