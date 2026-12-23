module

public import DiffuseObstruction.Rounding

@[expose] public section
namespace MultiplicationBudget.DiffuseObstruction
open Packing Packing.Scale Pools CutRanks Variations AlgebraicBoundary Finset SharpLimits Specialization
noncomputable section

variable {A Ω : Type} [Fintype A] [Fintype Ω] [DecidableEq A]
  {e : Ω → A} {μ : A → ℝ} {w : ℝ} {L : ℕ}

lemma bound_label (h : ∀ a, freq e a ≤ w*μ a) (p : Probability μ)
    (cost : w ≤ 2) (x : A → ℕ) (z : ℕ) :
    atom (x ∘ e) z ≤ 2*weightAt x μ z := by
  rw [push_freq,weightAt,weightAt,mul_sum]
  apply sum_le_sum
  intro a _
  split
  · exact (h a).trans (mul_le_mul_of_nonneg_right cost (p.nonneg a))
  simp

lemma bound_product (h : ∀ a, freq e a ≤ w*μ a) (p : Probability μ)
    (cost : w^L ≤ 2) (x : A → ℕ) (z : ℕ) :
    atom (samples (x ∘ e) L) z ≤ 2*convolution x μ L z := by
  rw [push_samples,convolution,convolution,mul_sum]
  apply sum_le_sum
  intro q _
  split
  · apply (Finset.prod_le_prod₀ (s := univ) (fun i _ => freq_nonneg e (q i))
      (fun i _ => h (q i))).trans
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right cost (prod_nonneg (fun _ _ => p.nonneg _))
  simp

omit [DecidableEq A] in
/-- A real distribution on a finite support can be replaced by a
finite uniform sampler with simultaneous control at a prescribed
convolution length. No rationality of the original weights is needed. -/
theorem finite_law (x : A → ℕ) (p : Probability μ) (L : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U) (y : U → ℕ),
      (∀ u, ∃ a, y u = x a) ∧
      (∀ z, atom y z ≤ 2*weightAt x μ z) ∧
      (∀ z, atom (samples y L) z ≤ 2*convolution x μ L z) := by
  classical
  obtain ⟨N,hN,h₁,h₂⟩ := scale_ratio (Fintype.card A) L
  have live : Nonempty (Points μ N) :=
    Fintype.card_pos_iff.mp (hN.trans_le (point_count p N))
  have h := label_bound p hN
  exact ⟨Points μ N,inferInstance,live,x ∘ label μ N,fun u => ⟨_,rfl⟩,
    bound_label h p h₁ x,bound_product h p h₂ x⟩

end
end MultiplicationBudget.DiffuseObstruction
