module

public import LogRank.SlotDualCore

/-! Convert the pointwise formula to the normalized dual pairing. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t ε Γ : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype D]
  {a : X → D → ℝ} {b₀ : Y → D → ℝ} {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}
  {L : Matrix (D × I) X ℝ} {H : Matrix I X ℝ}
  {N : Matrix (D × J) Y ℝ} {B : Matrix J Y ℝ}
open SlotMix

omit [Fintype I] [Fintype J] in
theorem batch_kron (A : Matrix X I ℝ) (C : Matrix Y J ℝ) :
    batch (A ⊗ₖ C) = batch A ⊗ₖ batch C := by
  ext ⟨i,j⟩ ⟨p,q⟩
  simp only [batch,Fintype.card_prod,Nat.cast_mul,Real.sqrt_mul (by positivity : 0 ≤ (Fintype.card X:ℝ)),
    Matrix.smul_apply,smul_eq_mul,Matrix.kroneckerMap_apply,_root_.mul_inv_rev]
  ring

theorem batch_dot (P : Matrix X I ℝ) (a c : X) :
    batch P a ⬝ᵥ batch P c = (Fintype.card X:ℝ)⁻¹ * (P a ⬝ᵥ P c) := by
  change ((√(Fintype.card X:ℝ))⁻¹ • P a) ⬝ᵥ ((√(Fintype.card X:ℝ))⁻¹ • P c) = _
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,inv_pow,Real.sq_sqrt (by positivity)]

theorem twist_form (F : X → Y → ℝ) (A : Matrix X I ℝ) (C : Matrix Y J ℝ) :
    twist F (batch A) (batch C) =
      (Fintype.card (X × Y):ℝ)⁻¹ • twist F A C := by
  ext ⟨x,j⟩ ⟨i,y⟩
  simp only [twist,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,Fintype.card_prod,
    Nat.cast_mul,_root_.mul_inv_rev,batch_dot]
  ring

theorem batch_prod {Z : Type} [Fintype Z] (A B : Matrix X Z ℝ) :
    batch A * (batch B)ᵀ = (Fintype.card X:ℝ)⁻¹ • (A * Bᵀ) := by
  rw [batch,batch,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,inv_pow,
    Real.sq_sqrt (by positivity)]

theorem twist_eq (F : X → Y → ℝ) (h : ∀ i y, F i y = Γ * (a i ⬝ᵥ b₀ y))
    (P : Matrix X I ℝ) (Q : Matrix Y J ℝ) :
    twist F (batch P) (batch Q) =
      Γ • (batch (left a P Q) * (batch (right b₀ P Q))ᵀ) := by
  have hx : twist F P Q = Γ • (left a P Q * (right b₀ P Q)ᵀ) := by
    ext ⟨i,j⟩ ⟨x,y⟩
    change F i y * (Q j ⬝ᵥ Q y) * (P x ⬝ᵥ P i) =
      Γ * (left a P Q (i,j) ⬝ᵥ right b₀ P Q (x,y))
    rw [h,cross,mul_assoc Γ,mul_assoc Γ]
  rw [twist_form,hx,batch_prod,smul_comm]

end LogRank.SlotDual
