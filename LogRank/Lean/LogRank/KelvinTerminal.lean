module

public import LogRank.KelvinResidual

/-! Uniform heat price on the terminal polynomial and a single observed peak alternative. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Kelvin

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook

variable {I J : Type} [Fintype I] [Fintype J] {d k m n : ℕ}
    {M : Matrix I (I × I) ℝ} {β : I → ℕ} {F G : FieldOf I}
    {r T s t c ε : ℝ}

open Set

theorem warm_bound (hf : Within d F) (hc : 0 ≤ c) (β : I → ℕ) (t : ℝ) :
    sqMean d (warm β c t F) ≤ exp (6*c*d) * sqMean d F := by
  have hh (p : Celsius.Index I d) :
      (Celsius.gain (fun i => exp (c*g (β i) t)) p.2)^2 ≤ exp (6*c*d) := by
    rw [Celsius.gain_exp (fun i => g (β i) t) c,sq,← exp_add,exp_le_exp]
    have hl : Celsius.charge (fun i => g (β i) t) p.2 ≤ (d:ℝ)*3 := by
      have hu := sum_le_card_nsmul (univ : Finset (Fin p.1.val))
        (fun j => g (β (p.2 j)) t) (3:ℝ) (fun _ _ => g_le _ _)
      rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hu
      exact hu.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp p.1.isLt)) (by norm_num))
    linarith only [mul_le_mul_of_nonneg_left hl hc]
  rw [warm,Celsius.heat,Celsius.single_tint _ hf le_rfl le_rfl,
    Celsius.single_expand hf le_rfl le_rfl,mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [mul_left_comm (exp _),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hh p) (sq_nonneg _)) (Celsius.fee_nn _)

theorem Budget.choose {P O : ℝ → FieldOf I} {φ : ℝ → ℝ}
    (h : Budget M d r T β c ε) (hp : Free M d r T β c P)
    (hf : ∀ t, Within k (P t)) (hk : k+k ≤ d) (ho : ∀ t, Within d (O t))
    (hc : c ≤ 1/100) (hT : 0 ≤ T) (hφ : ContinuousOn φ (Icc 0 T))
    (hφ' : UpperSlope T φ) (hstop : O T = P T * P T) :
    ∃ t ∈ Icc 0 T,
      (∀ u ∈ Icc 0 T, discount φ u * fourth d β c P u ≤ discount φ t * fourth d β c P t) ∧
      ((t = T ∧ fourth d β c P T ≤ exp (6*c*d) * sqMean d (O T)) ∨
        (t < T ∧ fourth d β c P t ≤
          3 * (sqMean d (O t) + sqMean d (warm β (-c) t (O t - P t * P t))))) := by
  obtain ⟨t,ht,hm,he⟩ := h.peak_observation hp hf hk ho hc hT hφ hφ'
  refine ⟨t,ht,hm,?_⟩
  rcases ht.2.eq_or_lt with h'|h'
  · refine Or.inl ⟨h',?_⟩
    have he' := warm_bound (ho T) h.heat_nn β T
    rw [hstop] at he' ⊢
    exact he'
  exact Or.inr ⟨h',he.resolve_left h'.ne⟩

end LogRank.Kelvin
