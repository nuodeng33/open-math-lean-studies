module

public import LogRank.CelsiusMarkExpand

/-! The heat factor pays a marked derivative uniformly on every word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

omit [Fintype I] in
theorem charge_nn (hg : ∀ i, 0 ≤ g i) (w : Tape I n) : 0 ≤ charge g w :=
  sum_nonneg fun _ _ => hg _

omit [Fintype I] in
theorem marked_nn (hg : ∀ i, 0 ≤ g i) (p : Index I n) : 0 ≤ marked g p :=
  mul_nonneg (fee_nn p) (charge_nn hg _)

omit [Fintype I] in
theorem heated_nn (a : I → ℝ) (p : Index I n) : 0 ≤ heated a p :=
  mul_nonneg (fee_nn p) (sq_nonneg _)

omit [Fintype I] in
theorem gain_exp (g : I → ℝ) (ρ : ℝ) (w : Tape I n) :
    gain (fun i => exp (ρ*g i)) w = exp (ρ * charge g w) := by
  rw [charge,mul_sum,Real.exp_sum]
  rfl

omit [Fintype I] in
theorem exp_charge (g : I → ℝ) (ρ : ℝ) (w : Tape I n) :
    (2*exp 1*ρ) * charge g w ≤ (gain (fun i => exp (ρ*g i)) w)^2 := by
  rw [gain_exp,sq,← Real.exp_add]
  have h := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (2*(ρ*charge g w)-1)) (Real.exp_pos 1).le
  rw [← Real.exp_add,show 1+(2*(ρ*charge g w)-1) = ρ*charge g w + ρ*charge g w by ring] at h
  exact (le_of_eq (by ring)).trans h

omit [Fintype I] in
theorem heat_price (hg : ∀ i, 0 ≤ g i) {t : ℝ} (ht : t ≤ 2*exp 1*ρ)
    (p : Index I n) : t * marked g p ≤ heated (fun i => exp (ρ*g i)) p := by
  rw [marked,heated,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right ht (charge_nn hg _)).trans (exp_charge g ρ _)) (fee_nn _)

theorem single_mark (g : I → ℝ) (hf : Within k F) (hk : k ≤ d) :
    load d g F = ∑ p : Index I (d+1), marked g p * (bracket d (sample p F) 1)^2 := by
  refine Eq.trans ?_ (mark_insert g (fun U => (bracket d U 1)^2) hf d)
  exact sum_congr rfl fun i _ => congrArg (g i * ·)
    (single_expand (hf.part i) (by omega) le_rfl)

theorem heat_load (hf : Within k F) (hk : k ≤ d) (ρ : ℝ) (g : I → ℝ) :
    (2*exp 1*ρ) * load d g F ≤ sqMean d (tintField (fun i => exp (ρ*g i)) F) := by
  rw [single_mark g hf hk,single_tint _ hf hk (Nat.le_succ d),mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_assoc,marked,mul_left_comm (2*exp 1*ρ)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_charge g ρ _) (fee_nn _)) (sq_nonneg _)

end LogRank.Celsius
