module

public import LogRank.PulsePair

/-! A matrix frame gives an exact one-sided matching witness using a single lifted coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

variable {H L M Z Y : Type} [Fintype H] [Fintype L] [Fintype M] [Fintype Z]
    {C : Matrix H H ℝ} {D : Matrix L L ℝ} {Q : Matrix Z (H × L) ℝ}
    {A B : Matrix H L ℝ} {F : Matrix H M ℝ} {G : Matrix L M ℝ}
    {ρ a : ℝ} {z : Z → ℝ}

theorem stack_op (h : opLE A ρ) (M : Type) [Fintype M] :
    opLE (stack A M) ρ := by
  intro v
  rw [stack_test]
  refine (sum_le_sum (s := univ) fun j _ => h (fun i => v (i,j))).trans ?_
  rw [← Finset.mul_sum]
  simp only [dotProduct,Fintype.sum_prod_type]
  rw [sum_comm]

omit [Fintype L] in
theorem stack_action (he : Aᵀ * F = ρ • G) (hp : 0 < ρ) :
    (ρ⁻¹ • stack A M)ᵀ *ᵥ flat F = flat G := by
  have ht : (stack A M)ᵀ = stack Aᵀ M := by
    ext ⟨i,l⟩ ⟨j,k⟩
    simp [stack,eq_comm]
  rw [transpose_smul,smul_mulVec,ht,stack_flat,he]
  change ρ⁻¹ • ρ • flat G = _
  rw [inv_smul_smul₀ hp.ne']

theorem stack_short (h : opLE A (2*ρ)) (hp : 0 < ρ) :
    opLE (ρ⁻¹ • stack A M) 2 := by
  intro x
  rw [test_scale]
  refine (mul_le_mul_of_nonneg_left (stack_op h M x) (sq_nonneg _)).trans_eq ?_
  field_simp

omit [Fintype H] [Fintype L] in
theorem joined_lift (he : flat A = Qᵀ *ᵥ z) (hm : 0 < Fintype.card M) (ρ : ℝ) :
    flat (ρ⁻¹ • stack A M) = (joined Q M)ᵀ *ᵥ ((√(Fintype.card M:ℝ) / ρ) • z) := by
  rw [joined,transpose_smul,smul_mulVec,mulVec_smul,← diagonal_adj he,smul_smul,
    div_eq_mul_inv,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  rfl

theorem joined_cost (hz : z ⬝ᵥ z ≤ 1) (hp : 0 < a) (hr : a/2 ≤ ρ)
    (ht : 2 * √(Fintype.card M:ℝ) / a ≤ ((t^d:ℕ):ℝ)) :
    ((√(Fintype.card M:ℝ) / ρ) • z) ⬝ᵥ ((√(Fintype.card M:ℝ) / ρ) • z)
      ≤ ((t^d:ℕ):ℝ)^2 := by
  have hr' := lt_of_lt_of_le (half_pos hp) hr
  have hl : √(Fintype.card M:ℝ) / ρ ≤ ((t^d:ℕ):ℝ) := by
    refine (div_le_div_of_nonneg_left (by positivity) (half_pos hp) hr).trans ?_
    exact (by ring : √(Fintype.card M:ℝ) / (a/2) = 2 * √(Fintype.card M:ℝ) / a).trans_le ht
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq]
  exact (mul_le_of_le_one_right (sq_nonneg _) hz).trans (pow_le_pow_left₀ (by positivity) hl _)

end LogRank.Pulse
