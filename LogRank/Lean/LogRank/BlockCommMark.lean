module

public import LogRank.BlockCommLabels

/-! Retain the sign readout at the anchor and annihilate every opposite answer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockComm

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad ColumnCost
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype X] [Fintype Y] {f : X → Y → Bool}
 {a : X → I → ℝ} {B : Y → I → ℝ}

variable [Fintype U] {p z : X → U → ℝ} {x : X}

def Works (f : X → Y → Bool) (p : X → U → ℝ) (x : X) (y : Y) (w : U → ℝ) :=
  w ⬝ᵥ w ≤ 8 ∧ 1 ≤ w ⬝ᵥ p x ∧ ∀ i, f i y ≠ f x y → w ⬝ᵥ p i = 0

omit [Fintype X] in
theorem mark (H : Labels f a B h)
    (ha : Data a (h+1) (rate k) m h p z)
    {y : Y} {w : U → ℝ} (hw : w ⬝ᵥ w ≤ 4)
    (hv : ∀ i, w ⬝ᵥ p i = (z x ⬝ᵥ p i)*(B y ⬝ᵥ (a i-a x))) :
    Works f p x y (z x + (Paths.signed f x y/2) • w) := by
  refine ⟨?_,?_,?_⟩
  · have hb : z x ⬝ᵥ z x ≤ 3 := by
      rw [ha.norm]
      exact exp_cap (by positivity) (by simp)
    apply (pair_cap _ _).trans
    rw [sq_smul,div_pow,_root_.LogRank.Angle.sign_square]
    linarith only [hw,hb]
  · rw [add_dotProduct,ha.self,smul_dotProduct,hv x,sub_self,dotProduct_zero]
    simp
  intro i hi
  rw [add_dotProduct,smul_dotProduct,smul_eq_mul,hv i,dotProduct_sub,H.sign i,H.sign x]
  simp only [Paths.signed,of_apply]
  cases hx : f x y <;> cases hy : f i y <;> simp [hx,hy] at hi ⊢ <;> ring

omit [Fintype X] [Fintype I] [Fintype U] in
theorem many (g : Y → ℝ) (hn : ∀ y, 0 ≤ g y)
    (hh : ∑ y, g y ≤ (Fintype.card Y:ℝ)*2) :
    Fintype.card Y ≤ 2*(univ.filter fun y => g y ≤ 4).card := by
  have h : ∑ _ : Y, (4:ℝ) ≤ ∑ y, ((if g y ≤ 4 then 4 else 0) + g y) := by
    apply sum_le_sum
    intro y _
    split
    · exact le_add_of_nonneg_right (hn _)
    · simp; exact le_of_not_ge ‹¬ _›
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at h
  exact_mod_cast (show (Fintype.card Y:ℝ) ≤
      2*((univ.filter fun y => g y ≤ 4).card:ℝ) by linarith)

end LogRank.BlockComm
