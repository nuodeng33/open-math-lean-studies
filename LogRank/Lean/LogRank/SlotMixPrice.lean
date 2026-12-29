module

public import LogRank.SlotMixDistance

/-! Price from the signed product and the two local changes of covariance. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMix

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick SlotEntropy PairLaw
open scoped Kronecker
variable {D T : Type} {s t M : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype D]
  {a : X → D → ℝ} {b₀ : Y → D → ℝ} {P : Matrix X I ℝ} {Q : Matrix Y J ℝ}

theorem purchase {F : X → Y → ℝ} {Γ : ℝ} (hg : 0 < Γ) (ht : 0 ≤ t)
    (he : ∀ i y, F i y = Γ * (a i ⬝ᵥ b₀ y))
    (hl : Lift F P Q t) :
    Γ * nuclear (batch (left a P Q) * (batch (right b₀ P Q))ᵀ) ≤ t := by
  obtain ⟨Z,_,L,R,hL,hR,hs⟩ := hl
  let A : Matrix (X × Y) Z ℝ := Matrix.of fun p => L p.1 p.2
  let B : Matrix (X × Y) Z ℝ := Matrix.of fun p => R p.2 p.1
  have hx : left a P Q * (right b₀ P Q)ᵀ = Γ⁻¹ • (A*Bᵀ) := by
    ext ⟨i,j⟩ ⟨x,y⟩
    change left a P Q (i,j) ⬝ᵥ right b₀ P Q (x,y) = Γ⁻¹ * (L i j ⬝ᵥ R y x)
    rw [cross,hs,he, mul_assoc Γ, mul_assoc Γ,inv_mul_cancel_left₀ hg.ne']
  have hy : batch (left a P Q) * (batch (right b₀ P Q))ᵀ = Γ⁻¹ • (batch A*(batch B)ᵀ) := by
    simp only [batch,transpose_smul,Matrix.smul_mul,Matrix.mul_smul,hx,smul_comm Γ⁻¹]
  have hb : nuclear (batch A * (batch B)ᵀ) ≤ t := by
    apply le_of_sq_le_sq _ ht
    rw [sq t]
    apply (nuclear_charge _ _).trans
    rw [mass_trans]
    exact mul_le_mul (uniform_mass ht fun p => hL p.1 p.2)
      (uniform_mass ht fun p => hR p.2 p.1) (mass_nn _) ht
  rw [hy]
  exact (mul_le_mul_of_nonneg_left (nuclear_smul _ (inv_nonneg.mpr hg.le)) hg.le).trans
    ((mul_inv_cancel_left₀ hg.ne' _).trans_le hb)

theorem price [Nonempty X] [Nonempty Y] {F : X → Y → ℝ} {Γ : ℝ}
    (hg : 0 < Γ) (ht : 0 ≤ t) (he : ∀ i y, F i y = Γ * (a i ⬝ᵥ b₀ y))
    (hl : Lift F P Q t)
    (ha : ∀ i, a i ⬝ᵥ a i = 1) (hb : ∀ j, b₀ j ⬝ᵥ b₀ j = 1)
    (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ j, Q j ⬝ᵥ Q j = 1) :
    Γ * (1 - (deviation a P + deviation b₀ Q)/2) ≤ t := by
  have hf := SlotFidelity.fidelity (batch (left a P Q)) (batch (right b₀ P Q))
    (mass_one (left_unit ha hp hq)) (mass_one (right_unit hb hp hq))
  rw [batch_eq,batch_eq] at hf
  exact (mul_le_mul_of_nonneg_left ((sub_le_sub_left
    (div_le_div_of_nonneg_right (distance a b₀ hp hq) (by norm_num : (0:ℝ) ≤ 2))
    _).trans hf) hg.le).trans (purchase hg ht he hl)

end LogRank.SlotMix
