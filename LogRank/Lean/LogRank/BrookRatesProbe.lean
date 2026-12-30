module

public import LogRank.BrookRatesBands

/-! A single preimage controls the entire weighted letter except for its terminal band. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression Sobolev Real
open scoped Classical
variable {Z : Type} [Fintype Z] {d N : ℕ} {u : Coef Z d} {T t η : ℝ}

theorem rate_diagonal {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ} {c : ℝ}
    (hx : ∀ i, |x i| ≤ c) : Cost (diagonal x) (c^2) := by
  apply RateGram.by_columns (x := fun i => x i * x i)
  · rw [diagonal_transpose,diagonal_mul_diagonal]
  intro i
  simpa only [sq_abs,← sq] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2

theorem rate_diagonal_short {I : Type} [Fintype I] [DecidableEq I] {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, x i ≤ 1) : Moment.Contractive (diagonal x) := by
  have he := rate_diagonal (x := x) (fun i => (abs_of_nonneg (hx i)).trans_le (hu i))
  intro z
  simpa only [one_pow,one_mul,en,Moment.test] using he z

theorem W_pace {i : ℕ} (ht : t ≤ T) (hi : (16:ℝ)^i ≤ exp T) :
    W T i t * 16^i ≤ 2 * exp t := by
  have hh := W_upper t hi
  have hn := W_pos T i t
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow]
  have he : W T i t ^ 2 ≤ W T i t := by
    rw [sq]
    exact mul_le_of_le_one_right hn.le (W_le_one i ht)
  exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans
    (hh.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)))

def bandDial (u : Coef Z d) (N : ℕ) (t : ℝ) : Op Z d :=
  diagonal (fun i => W (bandTime (N+1)) (band u N i) t)

def earlyDial (u : Coef Z d) (N : ℕ) (t : ℝ) : Op Z d :=
  diagonal (fun i => if band u N i ≤ N then W (bandTime (N+1)) (band u N i) t else 0)

theorem bandDial_short (u : Coef Z d) (ht : t ≤ bandTime (N+1)) :
    Moment.Contractive (bandDial u N t) :=
  rate_diagonal_short (fun _ => (W_pos _ _ _).le) (fun _ => W_le_one _ ht)

theorem earlyDial_short (u : Coef Z d) (ht : t ≤ bandTime (N+1)) :
    Moment.Contractive (earlyDial u N t) := by
  apply rate_diagonal_short
  · intro i
    split
    · exact (W_pos _ _ _).le
    exact le_rfl
  intro i
  split
  · exact W_le_one _ ht
  exact zero_le_one

theorem early_probe (hu : central u) (ht : t ≤ bandTime (N+1)) :
    Probe u (4^d * (2 * exp t)) (letter (Q u) * earlyDial u N t) := by
  obtain ⟨C,hC,hc⟩ : ∃ C : Op Z d, earlyDial u N t = (Q u)ᵀ * kernel u * C ∧
      Cost C ((2*exp t)^2) := by
    refine band_preimage u N (fun i hi => ite_eq_right (not_le.mpr hi)) ?_
    intro i hi
    rw [ite_eq_left hi,abs_of_pos (W_pos _ _ _)]
    exact W_pace ht (band_le_exp (Nat.le_succ_of_le hi))
  have he : letter (Q u) * earlyDial u N t = down Z d * (kernel u * C) := by
    rw [letter_eq,hC,Matrix.mul_assoc,← Matrix.mul_assoc (Q u),
      ← Matrix.mul_assoc (Q u),Q_left,Matrix.one_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (center Z d),center_kernel hu]
  refine ⟨projected_short (letter_short (Q_right u)) (earlyDial_short u ht),
    up Z d * C,?_,?_⟩
  · rw [he]
    exact physical (v := u) (C := C) rfl
  rw [mul_pow]
  exact up_cost.comp hc (by positivity)

end LogRank.Square.Fast.Brook
