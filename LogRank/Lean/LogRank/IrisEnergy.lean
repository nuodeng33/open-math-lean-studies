module

public import LogRank.IrisGram
public import LogRank.BrookPlugSeries
public import LogRank.BrookReadShow

/-! Exact Fock energies of the original observable and its first marked slot. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {r α : ℝ} {L : R →ₗ[ℝ] ℝ} {x : I → R}

theorem energy_scaled (A : Matrix I I ℝ) (a : ℝ) (y : Tape I n → ℝ) :
    Mica.energy A (a • y) = a^2 * Mica.energy A y := by
  rw [Mica.energy,Mica.energy,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul]
  simp only [smul_eq_mul,sq,mul_assoc]

theorem score_gram (B : Matrix I J ℝ) (d : ℕ) (ε r : ℝ) (h : L 1 = 0) (x : I → R) :
    Mica.score d ε (packet r L x) (B*Bᵀ) =
      ε + sqMean d (showAt d L (r • cols x B) 1) := by
  have he : en (tensorRead L (cols x B) 0) = 0 := by simp [en_sum,tensorRead,h]
  rw [Mica.score,showAt_tensor_energy,sum_range_succ',he,mul_zero,add_zero]
  refine congrArg (ε + ·) (sum_congr rfl fun j _ => ?_)
  rw [packet,energy_scaled,← pow_mul,Nat.mul_comm (j+1) 2,gram]
  ring

private theorem shift_end (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (B : Matrix I J ℝ) (L : R →ₗ[ℝ] ℝ) (v : I → ℝ) :
    en (tensorRead (wordShift L (lin x v)) (cols x B) d) = 0 := by
  rw [en_sum]
  refine sum_eq_zero fun w _ => ?_
  have hc := (cols_deep hx B).word_prod w
  have ht := Ideal.mul_mem_mul (lin_deep hx v) hc
  rw [← pow_succ',hp,Ideal.mem_bot] at ht
  rw [tensorRead,wordShift_apply,ht,map_zero]
  norm_num

theorem response_gram (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (B : Matrix I J ℝ) (L : R →ₗ[ℝ] ℝ) (r : ℝ) (v : I → ℝ) :
    Mica.response d (packet r L x) (B*Bᵀ) v =
      r^2 * sqMean d (showAt d L (r • cols x B) (lin x v)) := by
  rw [Mica.response,← showAt_initial,showAt_tensor_energy,sum_range_succ,
    shift_end hx hp,mul_zero,add_zero,Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mark,energy_scaled,pow_succ r j,mul_pow,← pow_mul,Nat.mul_comm j 2,gram]
  ring

end LogRank.Iris
