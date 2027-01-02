module

public import LogRank.CelsiusWord

/-! Insert one marked letter, then average over its position using commutation of derivatives. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Celsius

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {F G : FieldOf I} {a b g : I → ℝ} {ρ : ℝ}

theorem mark_word (g : I → ℝ) (S : FieldOf I → ℝ) (hf : Within k F) (n : ℕ) :
    (∑ w : Tape I (n+1), charge g w * S (wordPart w F)) =
      ((n:ℝ)+1) * ∑ i, g i * ∑ w : Tape I n, S (wordPart w (part i F)) := by
  induction n generalizing k F with
  | zero =>
    rw [Match.sum_cons]
    simp [charge,wordPart_cons,wordPart_zero]
  | succ n ih =>
    rw [Match.sum_cons]
    simp only [charge_cons,wordPart_cons,add_mul,sum_add_distrib,← mul_sum]
    have hh : (∑ i, ∑ w : Tape I (n+1), charge g w * S (wordPart w (part i F))) =
        ((n:ℝ)+1) * ∑ i, g i * ∑ w : Tape I (n+1), S (wordPart w (part i F)) := by
      simp only [fun i => ih (hf.part i),← mul_sum]
      rw [sum_comm]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      rw [Match.sum_cons,← mul_sum]
      refine congrArg (g i * ·) (sum_congr rfl fun j _ => sum_congr rfl fun w _ => ?_)
      rw [wordPart_cons,part_comm i j hf]
    rw [hh,Nat.cast_succ]
    ring

theorem mark_insert (g : I → ℝ) (S : FieldOf I → ℝ) (hf : Within k F) (m : ℕ) :
    (∑ i, g i * ∑ p : Index I m, fee p * S (sample p (part i F))) =
      ∑ p : Index I (m+1), (fee p * charge g p.2) * S (sample p F) := by
  have h₁ (i : I) : (∑ p : Index I m, fee p * S (sample p (part i F))) =
      ∑ n ∈ range (m+1), (n.factorial:ℝ)⁻¹ * ∑ w : Tape I n, S (wordPart w (part i F)) :=
    index_sum (fun _ w => S (wordPart w (part i F))) m
  simp only [h₁,mul_sum]
  rw [sum_comm]
  have h₂ := index_sum (fun _ w => charge g w * S (wordPart w F)) (m+1)
  simp only [← mul_assoc] at h₂
  unfold sample
  conv_rhs => rw [h₂,sum_range_succ']
  have hz (w : Tape I 0) : charge g w = 0 := by simp [charge]
  simp only [hz,zero_mul,sum_const_zero,mul_zero,add_zero]
  refine sum_congr rfl fun n _ => ?_
  rw [mark_word g S hf n,← mul_assoc]
  have hh : ((n+1).factorial:ℝ)⁻¹ * ((n:ℝ)+1) = (n.factorial:ℝ)⁻¹ := by
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
    field_simp
  rw [hh]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

end LogRank.Celsius
