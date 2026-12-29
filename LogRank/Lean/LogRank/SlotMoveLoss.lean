module

public import LogRank.SlotMovePrice

/-! The two entropy deficits enter additively in the price lower bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMove

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StatePick
variable {s t ρ : ℝ}

open PairLaw
variable [Fintype X] [Nonempty X] [Fintype I] [Fintype J] [Fintype U] [Nonempty U]
  {P : Matrix X I ℝ} {Q : Matrix X J ℝ} {F : X → X → ℝ}

theorem stack_norm (A : Matrix U I ℝ) {R : Matrix I I ℝ} (hp : R.PosSemidef)
    (hr : R * R = (Fintype.card U : ℝ)⁻¹ • (Aᵀ * A)) (ha : ∀ i, A i ⬝ᵥ A i = 1) :
    vector R ⬝ᵥ vector R = 1 := by
  rw [vector_dot,sym hp,hr,trace_smul,smul_eq_mul,trace_mul_comm]
  have he : (A * Aᵀ).trace = (Fintype.card U:ℝ) := by
    have hh (i : U) : (A * Aᵀ) i i = 1 := ha i
    simp only [Matrix.trace,diag_apply,hh,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [he,inv_mul_cancel₀ (by positivity)]

theorem agreement_bound (hp : ∀ i, P i ⬝ᵥ P i = 1) :
    agreement P ≤ 1 := by
  apply PairLaw.cap
  intro i
  apply PairLaw.cap
  intro j
  have he := Angle.nn (P i - P j)
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,hp,hp,dotProduct_comm (P j)] at he
  linarith only [he]

omit [Nonempty X] in
theorem trace_agreement {R : X → Matrix I I ℝ} (hp : ∀ i, (R i).PosSemidef) :
    agreement (stack R) = mean (fun i => mean (fun j => (R i * R j).trace)) := by
  apply PairLaw.eq_of
  intro i
  apply PairLaw.eq_of
  intro j
  rw [stack_dot,sym (hp j)]

theorem Walsh.loss (hw : Walsh F) (hf : ∀ i y, (F i y)^2 = 1) (ht : 0 ≤ t)
    (hl : Lift F P Q t) (hp : ∀ i, P i ⬝ᵥ P i = 1) (hq : ∀ i, Q i ⬝ᵥ Q i = 1) :
    √(Fintype.card X:ℝ) * (1-((1-agreement P)+(1-agreement Q))) ≤ t := by
  have hp' := agreement_bound hp
  have hq' := agreement_bound hq
  rcases le_or_gt (1-((1-agreement P)+(1-agreement Q))) 0 with h|h
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) h).trans ht
  apply le_trans _ (hw.price hf ht hl (by linarith) (by linarith))
  exact mul_le_mul_of_nonneg_left
    (by nlinarith only [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hq')])
    (by positivity)

end LogRank.SlotMove
