module

public import OriginalBlocks.Tail
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
namespace MultiplicationBudget.OriginalBlocks
open Finset ActivationBudget
noncomputable section

/-- q0 a/P ≥ C/2 with C=2^64, t>0, n≥16 and P≥n/2.
The lower bound on a follows from rounding up P/t. -/
lemma exposure_exponent {n t P a : ℝ} (hn : 0 < n) (ht : 0 < t) (hp : 0 < P)
    (hP : n/2 ≤ P) (ha : P/t ≤ a) :
    (2:ℝ)^63 ≤ (OriginalOuter.q0 P (n/t):ℝ)*(a/P) := by
  have hq : (2:ℝ)^64*P/(n/t) ≤ (OriginalOuter.q0 P (n/t):ℝ) := Nat.le_ceil _
  have ha0 : 0 ≤ a/P := div_nonneg (le_trans (by positivity) ha) hp.le
  have hd : (P/t)/P ≤ a/P := div_le_div_of_nonneg_right ha hp.le
  calc
    _ ≤ (2:ℝ)^64*(P/n) := by
      have h := (le_div_iff₀ hn).mpr (by linarith : (1/2:ℝ)*n ≤ P)
      have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^64)
      norm_num at h' ⊢
      exact h'
    _ = ((2:ℝ)^64*P/(n/t))*((P/t)/P) := by field_simp
    _ ≤ (OriginalOuter.q0 P (n/t):ℝ)*(a/P) := by
      exact mul_le_mul hq hd (by positivity) (by positivity)

lemma geometric_quarter (m : ℕ) :
    ∑ j ∈ range m, (1/4:ℝ)^j ≤ 4/3 := by
  rw [geom_sum_eq (by norm_num : (1/4:ℝ) ≠ 1)]
  have h := pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) m
  apply (div_le_iff_of_neg (by norm_num : (1/4:ℝ)-1 < 0)).mpr
  linarith

lemma exponential_quarter : (2:ℝ)^32*Real.exp (-((2:ℝ)^63)) ≤ 1/4 := by
  have h : -((2:ℝ)^63) ≤ -(34:ℝ)*Real.log 2 := by
    have hh := log_two_bounds.2
    norm_num
    linarith
  have he := Real.exp_le_exp.mpr h
  have h' : Real.exp (-(34:ℝ)*Real.log 2) = (2:ℝ)^(-34:ℝ) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
    congr 1
    ring
  rw [h'] at he
  calc
    _ ≤ (2:ℝ)^32*(2:ℝ)^(-34:ℝ) := mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by norm_num [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]

/-- Exact sum of the tail estimates over all exposed minimum labels.
The geometric sum factor 4/3 leaves room for the outer Fourier error. -/
theorem label_geometric {m n : ℕ} (w : Fin m → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hm : ∑ i, w i = 1) (d T : ℝ)
    (hd : ∀ i, d ≤ w i) (hq : (2:ℝ)^63 ≤ ((n+1:ℕ):ℝ)*d) :
    (∑ l : Fin (n+1) → Fin m, labelWeight w l*(2:ℝ)^(29+32*((minLabel l:ℝ)+1)-T)) ≤
      (4/3:ℝ)*(2:ℝ)^(61-T) := by
  classical
  let p : Fin m → ℝ := fun j => (2:ℝ)^(29+32*((j:ℝ)+1)-T)
  let R : ℝ := (2:ℝ)^32*Real.exp (-((2:ℝ)^63))
  change (∑ l, labelWeight w l*p (minLabel l)) ≤ _
  have hgroup : (∑ l : Fin (n+1) → Fin m, labelWeight w l*p (minLabel l)) =
      ∑ j : Fin m, (∑ l : Fin (n+1) → Fin m, if minLabel l=j then labelWeight w l else 0)*p j := by
    calc
      _ = ∑ j : Fin m, ∑ l ∈ univ with minLabel l=j, labelWeight w l*p (minLabel l) :=
        (Finset.sum_fiberwise univ minLabel (fun l => labelWeight w l*p (minLabel l))).symm
      _ = _ := ?_
    apply sum_congr rfl
    intro j hj
    rw [← sum_filter, sum_mul]
    apply sum_congr rfl
    intro l hl
    rw [(mem_filter.mp hl).2]
  rw [hgroup]
  calc
    _ ≤ ∑ j : Fin m, Real.exp (-((2:ℝ)^63)*(j:ℝ))*p j := by
      apply sum_le_sum
      intro j hj
      have h := tail_mass (n:=n) w hw hm d hd j
      have hmul := mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg j.val)
      have h' : -((n+1:ℕ):ℝ)*(j:ℝ)*d ≤ -((2:ℝ)^63)*(j:ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_right (h.trans (Real.exp_le_exp.mpr h')) (Real.rpow_nonneg (by norm_num) _)
    _ = ∑ j : Fin m, (2:ℝ)^(61-T)*R^j.val := by
      apply sum_congr rfl
      intro j hj
      dsimp [p,R]
      rw [mul_pow,← Real.exp_mul_natCast,← pow_mul]
      rw [← Real.rpow_natCast (2:ℝ) (32*j.val)]
      have hp : (2:ℝ)^(29+32*((j:ℝ)+1)-T) = (2:ℝ)^(61-T)*(2:ℝ)^((32*j.val:ℕ):ℝ) := by
        rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
        congr 1
        push_cast
        ring
      rw [hp]
      ring
    _ ≤ (4/3:ℝ)*(2:ℝ)^(61-T) := by
      rw [← mul_sum]
      have h : (∑ j : Fin m, R^j.val) ≤ 4/3 := by
        rw [Fin.sum_univ_eq_sum_range]
        exact (sum_le_sum fun j hj => pow_le_pow_left₀ (by positivity : 0 ≤ R)
          exponential_quarter j).trans (geometric_quarter m)
      calc
        _ ≤ (2:ℝ)^(61-T)*(4/3:ℝ) := mul_le_mul_of_nonneg_left h (by positivity)
        _ = _ := mul_comm _ _

end
end MultiplicationBudget.OriginalBlocks
