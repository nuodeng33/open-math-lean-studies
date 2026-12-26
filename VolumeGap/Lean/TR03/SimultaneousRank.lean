module

public import TR03.Private
public import TR03.RankBound
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A common spectrum witnesses all proper-menu losses and the all-rank
volume-sampling estimate, with an explicit freely chosen contraction rank. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {n k m d : ℕ}

theorem small_rank_shift (hm : 1 ≤ m) (S : Finset (Fin n)) (hs : S.card = m)
    {a b c : ℝ} (hb : 0 < b) (hc : c < a*(k+1:ℝ)/b) (B : ℝ) :
    ∃ t : ℝ, 0 < t ∧ t * B < 1 ∧
      c * ((m:ℝ)*b) * elem univ m (bump S t) <
        a*(k+1:ℝ)*elem univ (m-1) (bump S t) := by
  let f (t : ℝ) := a*(k+1:ℝ)*elem univ (m-1) (bump S t) -
    c * ((m:ℝ)*b) * elem univ m (bump S t)
  have hf : Continuous f :=
    (continuous_const.mul (bump_cont S _)).sub (continuous_const.mul (bump_cont S _))
  have he : bump S 0 = mask S := funext fun i => add_zero (mask S i)
  have hchoose : m.choose (m-1) = m := by
    cases m with
    | zero => omega
    | succ m => exact Nat.choose_succ_self_right m
  have hp : 0 < f 0 := by
    unfold f
    rw [he,elem_mask,elem_mask,hs,Nat.choose_self,Nat.cast_one,mul_one,hchoose]
    linarith only [mul_lt_mul_of_pos_right ((lt_div_iff₀ hb).mp hc)
      (Nat.cast_pos.mpr hm : (0:ℝ) < m)]
  let g (t : ℝ) := min (1-t*B) (f t)
  have hg : Continuous g :=
    (continuous_const.sub (continuous_id.mul continuous_const)).min hf
  by_contra! hn
  have hz : g 0 ≤ 0 := by
    refine close_at_zero hg (continuous_const (y := (0:ℝ))) fun t ht => ?_
    by_cases hB : t * B < 1
    · exact min_le_of_right_le (sub_nonpos.mpr (hn t ht hB))
    exact min_le_of_left_le (sub_nonpos.mpr (not_lt.mp hB))
  exact hz.not_gt (lt_min (by norm_num) hp)

theorem simultaneous_rank (hn : k+m=n) (hd : 1 ≤ d) (hdm : d ≤ m) {c A : ℝ}
    (hc₁ : 1 < c) (hc : c < 3*(d:ℝ)*(k+1:ℝ)/((k+(d:ℝ))*(d+2:ℝ))) (ha : 0 < A) :
    ∃ l : Fin n → ℝ, Positive l ∧ c*x k l < y k l ∧
      menu k (n.choose k) l = x k l ∧
      ∀ j, 1 ≤ j → j < n.choose k → A*y k l < menu k j l := by
  have hi : k+m=Fintype.card (Fin n) := by simpa using hn
  have hm := hd.trans hdm
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  obtain ⟨S,hS⟩ := powersetCard_nonempty.mpr
    (show m ≤ (univ : Finset (Fin n)).card by rw [card_univ]; omega)
  have hs := (mem_powersetCard.mp hS).2
  have hn' : k+S.card = Fintype.card (Fin n) := by rw [hs,hi]
  obtain ⟨t,ht,hB,he⟩ := small_rank_shift hm S hs (by positivity) hc (A*((k+1:ℝ)*S.card))
  have hp := bump_pos S ht
  have hl := recip_pos hp
  refine ⟨_,hl,?_,by simpa using menu_all hl (show k ≤ Fintype.card (Fin n) by omega),?_⟩
  · have hc' : 0 < c := zero_lt_one.trans hc₁
    have hh : ∀ P : Sq (Fin n), Projection P → P.trace = (m:ℝ) →
        3*(d:ℝ) * layer (m-1) P ≤ (m:ℝ) * ((k+(d:ℝ))*(d+2:ℝ)) * layer m P := by
      intro P hP htr
      have hg := layer_carry hd hdm (fun hp ht => Cof.layer_bound hd hp ht) hP htr
      have hx : (Fintype.card (Fin n):ℝ) - m = k :=
        sub_eq_iff_eq_add.mpr (by exact_mod_cast hi.symm)
      rw [hx,mul_assoc (m:ℝ) ((k:ℝ)+d) ((d:ℝ)+2)] at hg
      exact hg
    have hu := mul_le_mul_of_nonneg_left (RankTransfer.cap hn hm (by positivity) hh S hs ht) hc'.le
    have hden := elem_top_pos (k := m) hp (by omega)
    have hg := (lt_div_iff₀ hden).mpr he
    rw [y_compl hl hi hm,recip_recip]
    rw [mul_div_assoc] at hg
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 3*(d:ℝ))
    linarith only [hg,hu]
  intro j hj hj'
  refine lt_of_lt_of_le ?_ (proper_penalty S hn' hj (by simpa using hj') ht)
  rw [← one_div,lt_div_iff₀ ht,mul_comm]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (bump_tail S hn' ht) ha.le) ht.le) hB

end TR03
