module

public import TR03.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Transfer a rank-m projection layer estimate to the positive-spectrum
ratio. Only scalar polynomials are evaluated at the singular endpoint. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Finset
variable {n k m d : ℕ} {a b : ℝ}

namespace RankTransfer

theorem mixed_prev {P : Sq (Fin n)} (hp : Projection P) (hm : 1 ≤ m)
    (ht : P.trace = m) : mixed m P = layer (m-1) P := by
  cases m with
  | zero => omega
  | succ m =>
    rw [Nat.cast_succ] at ht
    exact mixed_eq hp ht

theorem cap (hn : k+m=n) (hm : 1 ≤ m) (ha : 0 ≤ a)
    (h : ∀ P : Sq (Fin n), Projection P → P.trace = m →
      a * layer (m-1) P ≤ (m:ℝ) * b * layer m P)
    (S : Finset (Fin n)) (hs : S.card = m) {t : ℝ} (ht : 0 < t) :
    a * x k (recip (bump S t)) ≤ (m:ℝ) * b := by
  have hl := bump_pos S ht
  have hi : k+m=Fintype.card (Fin n) := by simpa using hn
  obtain ⟨V,hV⟩ := (le_x_compl (recip_pos hl) hi _).mp le_rfl
  rw [recip_recip] at hV
  have hp := mask_projection S V
  have htr : (gram (mask S) V).trace = m := by rw [mask_trace,hs]
  have hmass := mask_mass S V
  rw [hs] at hmass
  have hd : ∀ i, mask S i ≤ bump S t i := fun _ => le_add_of_nonneg_right ht.le
  have hx := dominated_mixed hp.psd (gram_pos hl V) (gram_order hd V) _ hV
  rw [mixed_prev hp hm htr] at hx
  apply le_of_mul_le_mul_right _ hmass
  rw [mul_assoc a]
  exact (mul_le_mul_of_nonneg_left hx ha).trans (h _ hp htr)

theorem polynomial_bound (hn : k+m=n) (hm : 1 ≤ m) (ha : 0 ≤ a)
    (h : ∀ P : Sq (Fin n), Projection P → P.trace = m →
      a * layer (m-1) P ≤ (m:ℝ) * b * layer m P)
    (S : Finset (Fin n)) (hs : S.card = m) (t : ℝ) (ht : 0 < t) :
    (a * (k+1:ℝ)) * elem univ (m-1) (bump S t) ≤
      (R n k * ((m:ℝ)*b)) * elem univ m (bump S t) := by
  have hk : k < n := by omega
  have hi : k+m=Fintype.card (Fin n) := by simpa using hn
  have hl := bump_pos S ht
  have hx := x_pos (recip_pos hl) (show k < Fintype.card (Fin n) by simpa using hk)
  have hr := (div_le_iff₀ hx).mp (ratio_le_R hk (recip_pos hl))
  have hc := cap hn hm ha h S hs ht
  have hy : a * y k (recip (bump S t)) ≤ R n k * ((m:ℝ)*b) := by
    refine (mul_le_mul_of_nonneg_left hr ha).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hc (zero_le_one.trans (R_basic hk).1)
  rw [y_compl (recip_pos hl) hi hm,recip_recip,← mul_assoc,← mul_div_assoc] at hy
  exact (div_le_iff₀ (elem_top_pos hl (by omega))).mp hy

theorem ratio (hn : k+m=n) (hm : 1 ≤ m) (ha : 0 ≤ a) (hb : 0 < b)
    (h : ∀ P : Sq (Fin n), Projection P → P.trace = m →
      a * layer (m-1) P ≤ (m:ℝ) * b * layer m P) :
    a * (k+1:ℝ) / b ≤ R n k := by
  obtain ⟨S,hs⟩ := powersetCard_nonempty.mpr
    (show m ≤ (univ : Finset (Fin n)).card by rw [card_univ,Fintype.card_fin]; omega)
  have hh := (mem_powersetCard.mp hs).2
  have hc := close_at_zero (continuous_const.mul (bump_cont S (m-1)))
    (continuous_const.mul (bump_cont S m)) (polynomial_bound hn hm ha h S hh)
  have he : bump S 0 = mask S := funext fun i => add_zero (mask S i)
  have hchoose : m.choose (m-1) = m := by
    cases m with
    | zero => omega
    | succ m => exact Nat.choose_succ_self_right m
  simp only [Pi.mul_apply] at hc
  rw [he,elem_mask,elem_mask,hh,Nat.choose_self,Nat.cast_one,mul_one,hchoose] at hc
  refine (div_le_iff₀ hb).mpr ?_
  exact le_of_mul_le_mul_right (by linarith only [hc]) (Nat.cast_pos.mpr hm : (0:ℝ)<m)

end RankTransfer

/-- A layer comparison after contracting to any rank d gives the stated
bound for the original TR-03 supremum. This includes m = 1. -/
theorem rank_transfer (hn : k+m=n) (hd : 1 ≤ d) (hdm : d ≤ m)
    (h : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι},
      Projection P → P.trace = (m:ℝ) →
      3*(d:ℝ) * layer (m-1) P ≤
        (m:ℝ) * ((Fintype.card ι : ℝ) - (m:ℝ) + d) * (d+2:ℝ) * layer m P) :
    3*(d:ℝ)*(k+1:ℝ)/((k+(d:ℝ))*(d+2:ℝ)) ≤ R n k := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  refine RankTransfer.ratio hn (hd.trans hdm) (by positivity) (by positivity) ?_
  intro P hp ht
  have he : (n:ℝ) - m = k := sub_eq_iff_eq_add.mpr (by exact_mod_cast hn.symm)
  have hy := h hp ht
  rw [Fintype.card_fin,he,mul_assoc (m:ℝ) ((k:ℝ)+d) ((d:ℝ)+2)] at hy
  exact hy

end TR03
