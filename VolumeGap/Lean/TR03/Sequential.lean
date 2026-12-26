module

public import TR03.Predict
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Star.Real

/-! Passing from an extension on the unobserved block to one admissible
joint set in the original dimension. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {A : Sq ι} {k : ℕ}

def postBlock (A : Sq ι) (L : Finset ι) : Sq ↥(Lᶜ : Finset ι) :=
  (inc Lᶜ)ᵀ * residual A L * inc Lᶜ

theorem postBlock_pos (h : A.PosDef) (L : Finset ι) : (postBlock A L).PosDef := by
  rw [postBlock,← precision_block h L]
  exact (pos_principal h.inv _).inv

theorem joint_exact (h : A.PosDef) (L : Finset ι) (T : Finset ↥(Lᶜ : Finset ι)) :
    ∃ I : Finset ι, L ⊆ I ∧ I.card = L.card + T.card ∧ err A I = err (postBlock A L) T := by
  let f (j : ↥(Tᶜ : Finset ↥(Lᶜ : Finset ι))) := j.val.val
  have hf : Function.Injective f := fun _ _ he => Subtype.ext (Subtype.ext he)
  refine ⟨(univ.image f)ᶜ,?_,?_,?_⟩
  · intro i hi
    apply mem_compl.mpr
    intro hm
    obtain ⟨j,_,he⟩ := mem_image.mp hm
    subst i
    exact (mem_compl.mp j.val.property) hi
  · rw [card_compl,card_image_of_injective _ hf,card_univ,Fintype.card_coe,card_compl,
      Fintype.card_coe,card_compl]
    have hu := card_le_univ T
    rw [Fintype.card_coe,card_compl] at hu
    have hv := card_le_univ L
    omega
  rw [schur h,compl_compl,schur (postBlock_pos h L)]
  change invTrace A⁻¹ (univ.image f) = _
  rw [invTrace_image _ hf,postBlock,← precision_block h L,
    nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (pos_principal h.inv Lᶜ).det_pos.ne')]
  rfl

theorem extend_balanced (h : A.PosDef) (hcard : 2*k = Fintype.card ι) (hk : 0 < k)
    (L : Finset ι) (hl : L.card ≤ k) (Q : Sq ↥(Lᶜ : Finset ι)) (hq : Projection Q)
    (hr : 2 * Q.trace ≤ ((k - L.card : ℕ):ℝ)) :
    ∃ I : Pick ι k, L ⊆ I.val ∧ err A I.val ≤ 2*((1-Q)*postBlock A L).trace := by
  have hu : k-L.card < Fintype.card (↥(Lᶜ : Finset ι)) := by
    rw [Fintype.card_coe,card_compl]
    omega
  obtain ⟨T,hT⟩ := extend_on_projection (postBlock_pos h L) hq hr hu
  obtain ⟨I,hI,he,hx⟩ := joint_exact h L T.val
  exact ⟨⟨I,by rw [he,T.property];omega⟩,hI,hx.le.trans hT⟩

theorem projection_trace_le {P : Sq ι} (hp : Projection P) (h : A.PosSemidef) :
    (P*A).trace ≤ A.trace := by
  have he := trace_pos_prod hp.compl.psd h
  rwa [Matrix.sub_mul,Matrix.one_mul,trace_sub,sub_nonneg] at he

theorem trace_contract (h : A.PosSemidef) {U : Matrix ι κ ℝ} (hu : Uᵀ * U = 1) :
    (Uᵀ * A * U).trace ≤ A.trace := by
  have hp : Projection (U*Uᵀ) :=
    ⟨by rw [transpose_mul,transpose_transpose],
      by rw [Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,hu,Matrix.one_mul]⟩
  rw [trace_mul_cycle]
  exact projection_trace_le hp h

end TR03
