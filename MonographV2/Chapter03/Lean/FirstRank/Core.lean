import FirstRank.WideRank
import FirstRank.MiddleRank
import FirstRank.LastRank
import FirstRank.ZeroPivots
import FirstRank.Projective
import FirstRank.Physical

namespace MultiplicationBudget.BReflection.FirstRank
open StagesB
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 19000
variable {E : Type} [Field E] [CharZero E]

theorem kernel_trivial (z : Point E) (H : Kernel z)
    (hi : AlgebraicIndependent ℚ (fixed z)) :
    z.m = 0 ∧ z.y = 0 ∧ z.f = 0 ∧ z.h = 0 ∧ z.j = 0 ∧ z.w = 0 ∧
      z.x = 0 ∧ z.o = 0 ∧ z.rho = 0 := by
  have hm : z.m = 0 := by
    by_contra hn
    exact wide_impossible (projective z z.m⁻¹) (H.scale _) (mul_inv_cancel₀ hn) hi
  have hy : z.y = 0 := by
    by_contra hn
    apply middle_impossible (projective z z.y⁻¹) (H.scale _) _ (mul_inv_cancel₀ hn) hi
    simp [projective,hm]
  have hf : z.f = 0 := by
    by_contra hn
    apply last_impossible (projective z z.f⁻¹) (H.scale _) _ _ (mul_inv_cancel₀ hn) hi
    · simp [projective,hm]
    · simp [projective,hy]
  exact ⟨hm,hy,hf,zero_h z H hm hy hf,zero_j z H hm hy hf,zero_w z H hm hy hf,
    zero_x z H hm hy hf,zero_o z H hm hy hf,zero_rho z H hm hy hf⟩

def OddSlot (i : Fin 31) := 13 ≤ i.val ∧ i.val < 21 ∨ 29 ≤ i.val
instance (i : Fin 31) : Decidable (OddSlot i) := by unfold OddSlot; infer_instance

/-- No rank loss of the first odd linear system above sixteen independent
fixed labels, even at degenerate values of the shape parameters. -/
theorem original_G_normal_rank (z : AffineB.Labels E)
    (hi : AlgebraicIndependent ℚ (fun i => G₀ z (evenIndex i)))
    (hz : ∀ i, G₀ z (oddIndex i) = 0) : ∀ i, OddSlot i → z i = 0 := by
  obtain ⟨hc,H⟩ := physical_kernel z hz
  have hy : AlgebraicIndependent ℚ (fixed (source z)) := by rw [fixed_source];exact hi
  have h := kernel_trivial _ H hy
  change z 15 = 0 ∧ z 16 = 0 ∧ z 17 = 0 ∧ z 29 = 0 ∧ z 14 = 0 ∧ z 30 = 0 ∧
    z 18 = 0 ∧ z 19 = 0 ∧ z 20 = 0 at h
  obtain ⟨h15,h16,h17,h29,h14,h30,h18,h19,h20⟩ := h
  intro i hi'
  fin_cases i <;> simp [OddSlot,hc,h15,h16,h17,h29,h14,h30,h18,h19,h20] at hi' ⊢

#print axioms kernel_trivial
#print axioms original_G_normal_rank
end
end MultiplicationBudget.BReflection.FirstRank
