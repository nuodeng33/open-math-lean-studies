module

public import LogRank.ExchangeControl

/-! A tunable bound on the mixed terms by completing the square. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {C : A → J → Matrix I O ℝ} {c : A → ℝ}

variable {p : Inputs A B J O → ℝ}


theorem pair_linear (t : ℝ) (x y : V → ℝ) :
    2 * t * (x ⬝ᵥ y) ≤ t^2 * en x + en y := by
  have h := en_nn (t • x - y)
  simp only [en,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm y x] at h
  rw [en,en]
  linarith only [h]

theorem energy_eq (C : A → J → Matrix I O ℝ) (hp : SymInput p) :
    energy C p = (∑ a, en (emit C p a)) +
      ∑ b, ∑ w, keep p b w ⬝ᵥ (∑ a, join (placed C a) *ᵥ keep p b w) := by
  apply mul_left_cancel₀ (by positivity : (Fintype.card B:ℝ)+1 ≠ 0)
  rw [← normalization]
  simp only [orbit_energy (symmetric_emit _ hp),← Finset.mul_sum,Finset.sum_add_distrib]
  congr 2
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [mixed_one,crossed_form,dotProduct_sum]
  rw [sum_comm]

theorem weighted (h : ∀ a, Bounds (C a) (c a)) (hp : SymInput p)
    {t : ℝ} (ht : 0 ≤ t) :
    2*t*energy C p ≤ 2*t*((Fintype.card A:ℝ)*en p) +
       Fintype.card B * (t^2*en p) + total C p := by
  have hbase : (∑ a, en (emit C p a)) ≤ (Fintype.card A:ℝ)*en p :=
    (sum_le_sum (s := univ) fun a _ => emit_norm h p a).trans_eq
      (by rw [sum_const,card_univ,nsmul_eq_mul])
  rw [energy_eq _ hp,mul_add,add_assoc]
  apply add_le_add (mul_le_mul_of_nonneg_left hbase (by positivity))
  rw [Finset.mul_sum,total,← nsmul_eq_mul,← card_univ,← sum_const,← Finset.sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  rw [← keep_norm p b,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact sum_le_sum fun w _ => pair_linear _ _ _

end LogRank.Exchange
