module

public import LogRank.DriftRead

/-! Optimize simultaneously over every decomposition of a later probe. The identity keeps both squared residuals. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

variable {M : Matrix I H ℝ} {P : Matrix I I ℝ} {a : ℝ}

theorem regression {x : I → ℝ} (ha : 0 < a) (h : Shrink M a P)
    (hη : τ^2*a = ξ^2) :
    ∃ c : H → ℝ, ∀ y : H → ℝ,
      ξ^2 * en y + τ^2 * en (x - M *ᵥ y) =
      τ^2 * (x ⬝ᵥ (x-P *ᵥ x)) + (ξ^2 * en (y-c) + τ^2 * en (M *ᵥ (y-c))) := by
  let e := x - P *ᵥ x
  let c := a⁻¹ • (Mᵀ *ᵥ e)
  have hm : M *ᵥ c = P *ᵥ x := by
    unfold c e
    rw [Matrix.mulVec_smul,h.normal,inv_smul_smul₀ ha.ne']
  have ht : Mᵀ *ᵥ e = a • c := (smul_inv_smul₀ ha.ne' _).symm
  have hb (v : H → ℝ) : e ⬝ᵥ (M *ᵥ v) = a * (v ⬝ᵥ c) := by
    rw [adjoint,ht,smul_dotProduct,smul_eq_mul,dotProduct_comm c v]
  have he : x ⬝ᵥ e = en e + a * en c := by
    have hx : x = e + M *ᵥ c := by rw [hm,sub_add_cancel]
    conv_lhs => rw [hx]
    rw [add_dotProduct,dotProduct_comm (M *ᵥ c),hb]
    rfl
  refine ⟨c,fun y => ?_⟩
  have hx : x - M *ᵥ y = e - M *ᵥ (y-c) := by rw [mulVec_sub,hm]; unfold e; abel
  rw [← hη,hx,en_sub e,hb,sub_dotProduct y c,en_sub y,he]
  simp only [en]
  ring

def penalty (P : Matrix I I ℝ) (A : Matrix I L ℝ) :=
  ∑ l, A.col l ⬝ᵥ (A.col l - P *ᵥ A.col l)

theorem optimal (h : Shrink M a P) (hη : τ^2*a = ξ^2) (A : Matrix I L ℝ) :
    ∃ C : Matrix H L ℝ, ∀ Y : Matrix H L ℝ,
      price τ ξ Y (A-M*Y) =
      τ^2 * penalty P A + price τ ξ (Y-C) (M*(Y-C)) := by
  choose c hc using fun i => regression (x := A.col i) h.pos h hη
  refine ⟨Matrix.of fun j i => c i j,fun Y => ?_⟩
  simp only [price,Square.mass_cols,penalty,Finset.mul_sum,← sum_add_distrib]
  exact sum_congr rfl (fun i _ => hc i (Y.col i))

theorem minimizing (h : Shrink M a P) (hη : τ^2*a = ξ^2) (A : Matrix I L ℝ) :
    ∃ C : Matrix H L ℝ, price τ ξ C (A-M*C) = τ^2 * penalty P A ∧
      ∀ Y : Matrix H L ℝ, τ^2 * penalty P A ≤ price τ ξ Y (A-M*Y) := by
  obtain ⟨C,hc⟩ := optimal h hη A
  refine ⟨C,?_,fun Y => (le_add_of_nonneg_right (price_nn _ _)).trans_eq (hc Y).symm⟩
  rw [hc,sub_self,Matrix.mul_zero]
  simp [price,Angle.mass_sum]

end LogRank.Drift
