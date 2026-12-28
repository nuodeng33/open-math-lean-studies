module

public import LogRank.ExchangeEnergy

/-! A dimension-free transfer estimate, including empty sectors and different bounds at every site. -/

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


/-- Use the usual square-root normalization for creation in an occupied sector.
The distinguished output site is retained in the outside sum. -/
def energy (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ) :=
  (∑ a, en (insertAll (emit C p a))) / ((Fintype.card B : ℝ) + 1)

theorem variable_bound (h : ∀ a, Bounds (C a) (c a)) {p : Inputs A B J O → ℝ}
    (hp : SymInput p) :
    energy C p ≤
      ((Fintype.card A:ℝ) + Fintype.card B * (1+∑ a, c a)) * en p := by
  rw [energy,div_le_iff₀ (by positivity)]
  exact (insertion_bound h hp).trans_eq (by ring)

theorem uniform_bound {M : J → Matrix I O ℝ} (h : Bounds M δ)
    {p : Inputs A B J O → ℝ} (hp : SymInput p) :
    energy (fun _ => M) p ≤
      (Fintype.card A + (Fintype.card B:ℝ) + δ * Fintype.card A * Fintype.card B) * en p := by
  refine (variable_bound (fun _ => h) hp).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  ring

theorem linear_bound (h : ∀ a, Bounds (C a) (c a)) (hc : (∑ a, c a) ≤ 1)
    {p : Inputs A B J O → ℝ} (hp : SymInput p) :
    energy C p ≤ (Fintype.card A + 2 * (Fintype.card B:ℝ)) * en p := by
  exact (variable_bound h hp).trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (by linarith : (1:ℝ) + ∑ a, c a ≤ 2)
    (by positivity : 0 ≤ (Fintype.card B:ℝ))).trans_eq (mul_comm _ _))) (en_nn p))

end LogRank.Exchange
