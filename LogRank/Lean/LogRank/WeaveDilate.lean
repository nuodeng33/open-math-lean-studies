module

public import LogRank.WeaveBalance

/-! Preserve both masks while varying the cross amplitude. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype I] {a : X → I → ℝ} {b₀ : Y → I → ℝ}

variable {J : Type} [Fintype J] {F : X → Y → ℝ} {Γ L : ℝ}

/-- A unit chart may decrease its cross amplitude while exactly preserving
both within-side Grams, so the mask matrices do not need to change. -/
theorem dilate (a : X → I → ℝ) (b₀ : Y → I → ℝ) (hg : 0 < Γ) (hl : Γ ≤ L) :
    ∃ (u : X → I ⊕ I → ℝ) (v : Y → I ⊕ I → ℝ),
      (∀ i x, u i ⬝ᵥ u x = a i ⬝ᵥ a x) ∧
      (∀ j y, v j ⬝ᵥ v y = b₀ j ⬝ᵥ b₀ y) ∧
      ∀ i y, u i ⬝ᵥ v y = (Γ / L)*(a i ⬝ᵥ b₀ y) := by
  let z := Γ/L
  have hz : 0 ≤ z := div_nonneg hg.le (hg.trans_le hl).le
  have hr : z ≤ 1 := (div_le_one (hg.trans_le hl)).mpr hl
  have he : 0 ≤ 1-z^2 := sub_nonneg.mpr (pow_le_one₀ hz hr)
  refine ⟨fun i => Sum.elim (a i) 0,
    fun y => Sum.elim (z • b₀ y) (√(1-z^2) • b₀ y),?_,?_,?_⟩
  · intro i x
    simp [dotProduct,Fintype.sum_sum_type]
  · intro j y
    rw [show ∀ (p q v w : I → ℝ),
        Sum.elim p q ⬝ᵥ Sum.elim v w = p ⬝ᵥ v + q ⬝ᵥ w from
      fun p q v w => by simp only [dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]]
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,← mul_assoc,
      mul_self_sqrt he]
    ring
  intro i y
  simp [dotProduct,Fintype.sum_sum_type,z,mul_sum,mul_left_comm]

theorem raise_cost {I J : Type} [Fintype I] [Fintype J]
    {u : Matrix X I ℝ} {v : Matrix Y J ℝ}
    (h : PairBlock.Lift F u v s) (hc : s ≤ t) :
    PairBlock.Lift F u v t := by
  obtain ⟨K,_,A,B,hA,hB,hf⟩ := h
  exact ⟨K,inferInstance,A,B,fun i j => (hA i j).trans hc,fun y x => (hB y x).trans hc,hf⟩

theorem remask {u : X → J → ℝ} {v : Y → J → ℝ}
    (h : PairBlock.Lift F (power u m) (power v n) s)
    (hu : ∀ i x, u i ⬝ᵥ u x = a i ⬝ᵥ a x)
    (hv : ∀ j y, v j ⬝ᵥ v y = b₀ j ⬝ᵥ b₀ y) :
    PairBlock.Lift F (power a m) (power b₀ n) s := by
  obtain ⟨K,_,A,B,hA,hB,hf⟩ := h
  refine ⟨K,inferInstance,A,B,hA,hB,?_⟩
  intro i y j x
  simp only [hf,power_dot,hu,hv]

end LogRank.Weave
