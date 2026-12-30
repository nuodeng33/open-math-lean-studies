module

public import LogRank.VineyardCloud

/-! The tail of the joint dictionary has a second-moment column envelope. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Compression Square
open scoped Classical

variable {X I J : Type} [Fintype X] [Fintype I] [Fintype J]
    {D : ℕ} {r θ : ℝ} {z : X → I → ℝ} {B : Fin D → X → J → ℝ}

private theorem geometric (D : ℕ) : (∑ n : Fin D, (1/2 : ℝ)^(n.val+1)) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => (1/2:ℝ)^(n+1)) D]
  have h : (∑ n ∈ range D, (1/2:ℝ)^(n+1)) + (1/2:ℝ)^D = 1 := by
    induction D with
    | zero => simp
    | succ D ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  exact (le_add_of_nonneg_right (by positivity)).trans_eq h

private theorem pair_decay (ht : 0 < θ) {t : ℝ} (ha : |t| ≤ θ^2)
    (n : ℕ) (hn : n ≠ 0) :
    θ^2 * ((amplitude θ n)^2 * |t|^(n+1)) ≤ (1/2 : ℝ)^(n+1)*(t^2/4) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hu : (1/2:ℝ)^(k+1+1) ≤ 1/4 :=
    (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
      (by omega : 2 ≤ k+1+1)).trans (by norm_num)
  rw [show |t|^(k+1+1) = |t|^k*t^2 by rw [show k+1+1=k+2 by omega,pow_add,sq_abs]]
  calc
    _ ≤ θ^2 * ((amplitude θ (k+1))^2 * ((θ^2)^k*t^2)) := by
      gcongr
    _ = ((1/2:ℝ)^(k+1+1))^2 * t^2 := by
      rw [amplitude,← pow_mul θ,Nat.mul_comm 2 k,pow_mul,inv_pow,pow_succ θ k]
      field_simp
    _ ≤ _ := by
      rw [sq ((1/2:ℝ)^(k+1+1)),mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hu (sq_nonneg t)).trans_eq (by ring)) (by positivity)

omit [Fintype X] in
private theorem good_tail (ht : 0 < θ) (hb : ∀ n x, en (B n x) ≤ 1)
    (h0 : ∀ n : Fin D, n.val = 0 → ∀ x, B n x = 0) (x y : X)
    (ha : |z x ⬝ᵥ z y| ≤ θ^2) :
    θ^2 * |(tensor D θ z B * (tensor D θ z B)ᵀ) x y| ≤ (z x ⬝ᵥ z y)^2/4 := by
  rw [tensor_gram]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg θ)).trans ?_
  rw [Finset.mul_sum]
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity) (geometric D))
  rw [Finset.sum_mul]
  refine sum_le_sum fun n _ => ?_
  by_cases hn : n.val = 0
  · rw [h0 n hn x,zero_dotProduct,mul_zero,abs_zero,mul_zero]
    positivity
  have hxy : |B n x ⬝ᵥ B n y| ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [sq_abs,one_pow]
    exact (Angle.cs _ _).trans ((mul_le_of_le_one_left (en_nn _) (hb n x)).trans (hb n y))
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg _),abs_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity)
    hxy) (sq_nonneg θ)).trans (pair_decay ht ha n.val hn)

theorem Cloud.high_cost (h : Cloud z D r θ) (hb : ∀ n x, en (B n x) ≤ 1)
    (h0 : ∀ n : Fin D, n.val = 0 → ∀ x, B n x = 0) :
    Cost (tensor D θ z B) ((Fintype.card X : ℝ)/(2*r*θ^2)) := by
  have hr := h.pos
  have ht := h.theta
  let H := tensor D θ z B
  apply gram_response_mean (by positivity)
  intro y
  have he : θ^2 * ∑ x, |(H * Hᵀ) x y| ≤
      ∑ x, ((z x ⬝ᵥ z y)^2/4 + if θ^2 < |z x ⬝ᵥ z y| then (θ⁻¹ ^ 2)^D else 0) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun x _ => ?_
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      exact (mul_le_of_le_one_left (abs_nonneg _)
        (pow_le_one₀ ht.le h.small)).trans
        ((tensor_dom hb x y).trans (envelope_all D ht h.small h.unit x y))
    · rename_i hg
      rw [add_zero]
      exact good_tail ht hb h0 x y (le_of_not_gt hg)
  rw [sum_add_distrib,← sum_div,← sum_filter,sum_const,nsmul_eq_mul] at he
  have he' := (h.angle _ (h.unit y)).trans
    (mul_le_mul_of_nonneg_right (allow_le hr ht h.small
      (by omega : 2*D ≤ 4*D+4)) (by positivity))
  have hh := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ (θ⁻¹ ^ 2)^D)
  rw [show θ^(2*D)/(64*r)*Fintype.card X*(θ⁻¹ ^ 2)^D =
      (Fintype.card X : ℝ)/(64*r) by rw [← pow_mul θ⁻¹,inv_pow]; field_simp] at hh
  apply (le_div_iff₀ (by positivity : 0 < 2*r*θ^2)).mpr
  have hk := h.cov _ (h.unit y)
  have hb' := (le_div_iff₀ (by positivity : 0 < 64*r)).mp hh
  unfold H at he
  linarith only [mul_le_mul_of_nonneg_left he hr.le,hk,hb',
    Nat.cast_nonneg (α := ℝ) (Fintype.card X)]

end LogRank.Vineyard
