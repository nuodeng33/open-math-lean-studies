module

public import LogRank.PhotonDecodeBase
public import LogRank.HaloCubeTrace
public import LogRank.SignBlocks
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Each requested answer has its own orthogonal test. Opposite answers
are annihilated, and a correct answer passes with uniform probability. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix
open scoped Classical

variable {I J X Y : Type} [Fintype I] [Fintype J] {a : ℝ} {f : X → Y → Bool}

private theorem paired_dot (v w : J → ℝ) (t z : I → ℝ) :
    Sum.elim v t ⬝ᵥ Sum.elim w z = v ⬝ᵥ w + t ⬝ᵥ z := by
  simp [dotProduct, Fintype.sum_sum_type]

theorem decode (z : X → I → ℝ) (u : X → J → ℝ) (L : Y → Matrix J I ℝ)
    (ha : 1 ≤ a) (hz : ∀ x, z x ⬝ᵥ z x = 1) (hu : ∀ x, u x ⬝ᵥ u x = 1)
    (hl : ∀ y v, (L y *ᵥ v) ⬝ᵥ (L y *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (he : ∀ y x, L y *ᵥ z x = Paths.signed f x y • u x) :
    ∃ ψ : X → J ⊕ I → ℝ, (∀ x, ψ x ⬝ᵥ ψ x = 1) ∧
      ∀ y b, ∃ P : Matrix (J ⊕ I) (J ⊕ I) ℝ, Pᵀ = P ∧ P * P = P ∧
        (∀ x, f x y = b → 4 / (1 + Real.sqrt a)^2 ≤ ψ x ⬝ᵥ P *ᵥ ψ x) ∧
        (∀ x, f x y ≠ b → P *ᵥ ψ x = 0) := by
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  obtain ⟨α, β, hsum, hcost, hgain⟩ := decode_scales ha'
  let ψ : X → J ⊕ I → ℝ := fun x => Sum.elim (α • u x) (β • z x)
  refine ⟨ψ, ?_, ?_⟩
  · intro x
    simp only [ψ, paired_dot, smul_dotProduct, dotProduct_smul, smul_eq_mul, hu, hz]
    linarith only [hsum]
  intro y b
  let s : ℝ := if b then -1 else 1
  have hs2 : s^2 = 1 := by cases b <;> norm_num [s]
  let M := Matrix.fromRows (β • (1 : Matrix J J ℝ)) ((α * s) • (L y)ᵀ)
  have hpair (x : X) (v : J → ℝ) :
      (M *ᵥ v) ⬝ᵥ ψ x = α * β * (1 + s * Paths.signed f x y) * (v ⬝ᵥ u x) := by
    simp only [ψ, M, fromRows_mulVec, smul_mulVec, one_mulVec, paired_dot,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [mulVec_transpose, ← dotProduct_mulVec, he, dotProduct_smul, smul_eq_mul]
    ring
  obtain ⟨P, hs, hp, hzero, hpass⟩ := column_test M
  refine ⟨P, hs, hp, ?_, ?_⟩
  · intro x hx
    have htest : (M *ᵥ u x) ⬝ᵥ (M *ᵥ u x) ≤ Real.sqrt a := by
      have h := Halo.bounded.transposed (M := L y) (a := a) (hl y) ha'.le (u x)
      rw [hu, mul_one] at h
      simp only [M, fromRows_mulVec, smul_mulVec, one_mulVec, paired_dot,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, hu]
      rw [← hcost]
      calc
        _ = β^2 + α^2 * s^2 * (((L y)ᵀ *ᵥ u x) ⬝ᵥ ((L y)ᵀ *ᵥ u x)) := by ring
        _ ≤ _ := by rw [hs2, mul_one]; gcongr
    have hx' : Paths.signed f x y = s := by simp [Paths.signed, hx, s]
    have hg : (M *ᵥ u x) ⬝ᵥ ψ x = 2 * α * β := by
      rw [hpair, hx', ← sq, hs2, hu]
      ring
    have hnn : 0 ≤ ψ x ⬝ᵥ P *ᵥ ψ x := by
      rw [← show (P *ᵥ ψ x) ⬝ᵥ (P *ᵥ ψ x) = ψ x ⬝ᵥ P *ᵥ ψ x by
        rw [dotProduct_mulVec, ← mulVec_transpose, hs, mulVec_mulVec, hp, dotProduct_comm]]
      exact Angle.nn _
    have h := (hpass (ψ x) (u x)).trans (mul_le_mul_of_nonneg_right htest hnn)
    rw [hg, hgain, mul_comm (Real.sqrt a)] at h
    exact (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr ha')).mp h
  · intro x hx
    apply hzero
    intro v
    have hx' : Paths.signed f x y = -s := by
      cases b <;> cases ht : f x y <;> simp_all only [Paths.signed, Matrix.of_apply,
        s, Bool.false_eq_true, ↓reduceIte, neg_neg, ne_eq, not_true_eq_false]
    rw [hpair, hx', mul_neg, ← sq, hs2, add_neg_cancel, mul_zero, zero_mul]

end LogRank.Photon
