module

public import RankCompetition.TR05.JetRobust
public import Mathlib.Algebra.Polynomial.Derivative

/-!
Polynomial moments of a centered two-root divided difference.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial

/-- Polynomial moments for two moving, centered roots. -/
def moment (q : ℕ) (z s : ℝ) : ℕ → ℝ
  | 0 => if q = 1 then 1 else 0
  | 1 => if q = 2 then 1 else 0
  | k+2 => if q = k+3 then 1 else
      ((z-s) * (k+2-(q:ℝ)) * moment q z s (k+1) +
        (k+1:ℝ)*z*s * moment q z s k) / (k+3-(q:ℝ))

theorem moment_low {q n : ℕ} (z s : ℝ) (h : n+1 ≤ q) :
    moment q z s n = if q = n+1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k+2 =>
      by_cases he : q = k+3
      · simp [moment,he]
      have h₁ : q ≠ k+1 := by omega
      have h₂ : q ≠ k+2 := by omega
      rw [moment,ih (k+1) (by omega) (by omega),ih k (by omega) (by omega)]
      simp [he,h₁,h₂]

theorem moment_base (q n : ℕ) (z : ℝ) :
    moment q z 0 n = if q = n+1 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k+2 =>
      rw [moment,ih (k+1) (by omega)]
      by_cases he : q = k+2
      · simp [he]
      simp [he]

theorem moment_rec (q n : ℕ) (z s : ℝ) :
    ((n:ℝ)+2-q)*moment q z s (n+1) =
      (z-s)*(n+1-(q:ℝ))*moment q z s n +
        (n:ℝ)*z*s*moment q z s (n-1) := by
  cases n with
  | zero =>
    by_cases h : q = 1
    · simp [moment,h]
    by_cases h' : q = 2
    · norm_num [moment,h']
    simp [moment,h,h']
  | succ n =>
    rw [moment]
    by_cases h : q = n+3
    · have h₀ := moment_low (q := q) (n := n) z s (by omega)
      have h₁ := moment_low (q := q) (n := n+1) z s (by omega)
      rw [Nat.succ_sub_one,h₀,h₁]
      simp [h]
      ring
    have hn : (n:ℝ)+3-(q:ℝ) ≠ 0 :=
      sub_ne_zero.mpr (Ne.symm (by exact_mod_cast h))
    rw [ite_eq_right h,Nat.succ_sub_one,Nat.cast_succ,show (n:ℝ)+1+2 = n+3 by ring,
      show (n:ℝ)+1+1 = n+2 by ring,mul_div_cancel₀ _ hn]

theorem moment_poly (q n : ℕ) : IsPoly (fun y : ℝ × ℝ => moment q y.1 y.2 n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => exact IsPoly.const _
    | 1 => exact IsPoly.const _
    | k+2 =>
      by_cases he : q = k+3
      · simp only [moment,he,ite_true]
        exact IsPoly.const _
      simp only [moment,ite_eq_right he,div_eq_mul_inv]
      exact ((((PMap.fst.scalar.sub PMap.snd.scalar).mul
        (IsPoly.const _)).mul (ih (k+1) (by omega))).add
          ((((IsPoly.const _).mul PMap.fst.scalar).mul PMap.snd.scalar).mul
            (ih k (by omega)))).mul (IsPoly.const _)

def extractAt (q : ℕ) (z s : ℝ) : ℝ[X] →ₗ[ℝ] ℝ :=
  Polynomial.lsum fun n => moment q z s n • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)

theorem extract_pow (q n : ℕ) (z s : ℝ) : extractAt q z s (X ^ n) = moment q z s n := by
  rw [← monomial_one_right_eq_X_pow]
  change Polynomial.sum _ (fun k x => moment q z s k * x) = _
  rw [sum_monomial_index _ _ (by simp),mul_one]

end RankCompetition.TR05.Jet
