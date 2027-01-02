module

public import LogRank.IvoryGram

/-! A square test of equal mass has exactly the same paired reads as a rectangular test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ivory

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Fold

variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J] {d m k : ℕ}
    {L η ξ : ℝ} {f : Coef Z d} {P : Op Z d}

theorem square_test {D : Matrix J I ℝ} (h : Contractive D) :
    ∃ B : Matrix J J ℝ, Contractive B ∧ Angle.mass B = Angle.mass D ∧ D*Dᵀ = B*Bᵀ := by
  have hg : (D*Dᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      posSemidef_self_mul_conjTranspose D
  obtain ⟨B,hb,he⟩ := Angle.root_exists hg
  have h₁ : D*Dᵀ = B*Bᵀ := by rw [Angle.sym hb,he]
  have h₂ : Contractive Bᵀ := by
    intro v
    rw [test,← adjoint B,mulVec_mulVec,← h₁,← mulVec_mulVec,adjoint D]
    exact h.trans v
  refine ⟨B,?_,?_,h₁⟩
  · simpa only [transpose_transpose] using h₂.trans
  rw [Angle.mass,Angle.mass,h₁]

theorem observation (a : Jade.Input m k L η ξ f P) (s : ℕ) (h₁ : 1 ≤ s) (h₂ : s ≤ d)
    {D : Matrix (Key Z d) I ℝ} (h : Contractive D) :
    L^(2*s) * en (read (P*D) (concat f f) s) ≤ η^2*(1+Angle.mass D) := by
  obtain ⟨B,hb,hm,he⟩ := square_test h
  have hg : P*D*(P*D)ᵀ = P*B*(P*B)ᵀ := by
    rw [transpose_mul,transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc D,he]
    simp only [Matrix.mul_assoc]
  rw [read_en hg,← hm]
  exact a.obs s h₁ h₂ B hb

end LogRank.Ivory
