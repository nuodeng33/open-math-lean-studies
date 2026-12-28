module

public import LogRank.ExchangeBalance

/-! Control of the full exchange energy by the sum of squared charges. -/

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


def loadSq (c : A → ℝ) := ∑ a, c a ^ 2

omit [DecidableEq A] in
theorem load_nn (c : A → ℝ) : 0 ≤ loadSq c :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem diagonals (h : ∀ a, Bounds (C a) (c a)) (p : Inputs A B J O → ℝ) :
    (∑ a, pairSum C p a a) ≤
      (Fintype.card B:ℝ) * ((1 + loadSq c) * en p) := by
  unfold pairSum
  rw [sum_comm]
  have ha (b : B) : (∑ a, ∑ w, (join (placed C a) *ᵥ keep p b w) ⬝ᵥ
      (join (placed C a) *ᵥ keep p b w)) ≤ (1 + loadSq c) * en p := by
    rw [sum_comm,← keep_norm p b,Finset.mul_sum]
    exact sum_le_sum fun w _ => (separated h).stack _
  exact (sum_le_sum (s := univ) fun b _ => ha b).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul])

theorem normalization (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ) :
    (∑ a, en (insertAll (emit C p a))) =
      ((Fintype.card B:ℝ)+1) * energy C p :=
  (mul_div_cancel₀ _ (by positivity : (Fintype.card B:ℝ)+1 ≠ 0)).symm

theorem total_bound (h : ∀ a, Bounds (C a) (c a)) (hp : SymInput p) :
    total C p ≤ (Fintype.card B:ℝ) * ((1 + loadSq c) * en p) +
      loadSq c * en p + loadSq c * energy C p := by
  have hu : (∑ a, en (before C p a)) ≤ loadSq c * en p := by
    rw [loadSq,Finset.sum_mul]
    exact sum_le_sum fun a _ => before_cost h a
  have hv : en (∑ a, after C p a) ≤ loadSq c * (((Fintype.card B:ℝ)+1) * energy C p) := by
    rw [← normalization]
    exact aggregate (fun a => (h a).nn) (fun a => en_nn _) (fun a => after_cost h a)
  let t := (Fintype.card B:ℝ)+1
  have ht : 0 < t := by unfold t; positivity
  have hmix := mul_le_mul_of_nonneg_left (add_le_add hu (diagonals h p)) ht.le
  have h₁ := mul_nonneg ht.le (en_nn (∑ a, before C p a))
  have h₂ : 0 ≤ ∑ a, en (after C p a) := sum_nonneg fun a _ => en_nn _
  apply le_of_mul_le_mul_left _ ht
  unfold t at *
  linarith only [balance C hp,hv,hmix,h₁,h₂]

end LogRank.Exchange
