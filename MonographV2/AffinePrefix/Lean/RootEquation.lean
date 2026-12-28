module
public import RootSeries
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.MvPolynomial.Eval

/-! Reversing at a specified degree uses the inverse variable. For a monic
degree nh polynomial, multiply the formal nth root of the reversal by X^h
at infinity. The row h+1 of that series is the coefficient of X⁻¹. -/
@[expose] public section
namespace MF25.ChapterSix.RootGeneral
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 4800

open Polynomial
open scoped Polynomial

variable {A B : Type} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]

theorem step_map (f : A →ₐ[ℚ] B) (n : ℕ) (a : ℕ → A) (b : ℕ → B)
    (ha : ∀ i, f (a i) = b i) (k : ℕ) :
    f (step n a k) = step n b k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [step,step,map_one]
    | succ k =>
      let p := PowerSeries.mk (fun j => if _h : j < k+1 then step n a j else 0)
      let q := PowerSeries.mk (fun j => if _h : j < k+1 then step n b j else 0)
      have eq : PowerSeries.map f.toRingHom p = q := by
        apply PowerSeries.ext
        intro i
        unfold p q
        rw [PowerSeries.coeff_map,PowerSeries.coeff_mk,PowerSeries.coeff_mk]
        by_cases hi : i < k+1
        · rw [dite_eq_left hi,dite_eq_left hi]; exact ih i hi
        rw [dite_eq_right hi,dite_eq_right hi,map_zero]
      have hn : f (PowerSeries.coeff (k+1) (p^n)) = PowerSeries.coeff (k+1) (q^n) := by
        change f.toRingHom _ = _
        rw [←PowerSeries.coeff_map,map_pow,eq]
      rw [step,step]
      simp only [map_mul,map_sub,f.commutes,ha]
      exact congrArg (fun t : B => algebraMap ℚ B (1/(n:ℚ)) * (b (k+1) - t)) hn

def reversed (d : ℕ) (Y : ℝ[X]) : PowerSeries ℝ := (reflect d Y : ℝ[X])
def residue (n h : ℕ) (Y : ℝ[X]) :=
  PowerSeries.coeff (h+1) (series n (reversed (n*h) Y))

def row (d : ℕ) (k : ℕ) : MvPolynomial (Fin (d+1)) ℚ :=
  if k ≤ d then MvPolynomial.X ⟨d-k,by omega⟩ else 0

def equation (n h : ℕ) := step n (row (n*h)) (h+1)

def slots (d : ℕ) (Y : ℝ[X]) (i : Fin (d+1)) := Y.coeff i.val

theorem reversed_coeff {k d : ℕ} (Y : ℝ[X]) (hk : k ≤ d) :
    PowerSeries.coeff k (reversed d Y) = Y.coeff (d-k) := by
  rw [reversed,Polynomial.coeff_coe,coeff_reflect,revAt_le hk]

theorem reversed_top {d : ℕ} {Y : ℝ[X]} (hm : Y.coeff d = 1) :
    PowerSeries.coeff 0 (reversed d Y) = 1 := by
  rw [reversed_coeff _ (Nat.zero_le _),Nat.sub_zero,hm]

theorem equation_value {Y : ℝ[X]} (n h : ℕ) (hy : Y.natDegree ≤ n*h) :
    MvPolynomial.aeval (slots (n*h) Y) (equation n h) = residue n h Y := by
  rw [equation,residue,series,PowerSeries.coeff_mk]
  apply step_map
  intro i
  by_cases hi : i ≤ n*h
  · rw [row,ite_eq_left hi,MvPolynomial.aeval_X,reversed_coeff _ hi]
    rfl
  rw [row,ite_eq_right hi,map_zero,reversed,Polynomial.coeff_coe,coeff_reflect,
    revAt_eq_self_of_lt (by omega : n*h < i),coeff_eq_zero_of_natDegree_lt (by omega)]

theorem reversed_pow {h : ℕ} {P : ℝ[X]} (hp : P.natDegree ≤ h) (n : ℕ) :
    reversed (n*h) (P^n) = reversed h P ^ n := by
  unfold reversed
  rw [← Polynomial.coe_pow]
  congr 1
  induction n with
  | zero =>
    rw [zero_mul,pow_zero,pow_zero]
    simp
  | succ n ih =>
    rw [Nat.succ_mul,pow_succ,pow_succ,
      reflect_mul _ _ (natDegree_pow_le.trans (Nat.mul_le_mul_left n hp)) hp,ih]

#print axioms equation_value
#print axioms reversed_pow
end
end MF25.ChapterSix.RootGeneral
