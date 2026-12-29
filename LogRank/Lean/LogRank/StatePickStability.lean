module

public import LogRank.StatePickChoice

/-! A simultaneous square-root bound with logarithmic cost for conditioning. The estimate is independent of the least positive eigenvalue. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {z : Matrix X Z ℝ} {S T : Finset X}

omit [Fintype X] in
theorem Chosen.stable (h : Chosen z t T) (ht : 0 ≤ t)
    (hs : S ⊆ T) (hn : S.Nonempty) :
    t * mass ((view z S).rt - (view z T).rt) ≤ 1 + log ((T.card:ℝ)/S.card) := by
  have hh := h S hs hn
  unfold merit at hh
  rw [log_div (card_pos (hn.mono hs)).ne' (card_pos hn).ne']
  have hu := mul_le_mul_of_nonneg_left (avg_cut z hs) ht
  have he : ((T\S).card:ℝ) = T.card - (S.card:ℝ) := by
    rw [card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  have hv := h.credit (S := T\S) sdiff_subset
  rw [he] at hu hv
  apply le_of_mul_le_mul_left _ (card_pos hn)
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hh (card_pos hn).le]

omit [Fintype X] [Fintype Z] in
theorem log_scale {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a ≤ 2^n * b) :
    log ((a:ℝ)/b) ≤ n := by
  have hp : 0 < (a:ℝ)/b := by positivity
  have hs : (a:ℝ)/b ≤ 2^n := (div_le_iff₀ (by positivity)).2 (by exact_mod_cast h)
  apply (log_le_log hp hs).trans
  rw [Real.log_pow]
  exact mul_le_of_le_one_right (by positivity) ((log_le_sub_one_of_pos (by norm_num :
    (0:ℝ) < 2)).trans (by norm_num))

omit [Fintype X] [Fintype Z] in
theorem from_log {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : log ((a:ℝ)/b) ≤ n) :
    a ≤ 2^(2*n) * b := by
  have hs : (a:ℝ)/b ≤ 2^(2*n) := by
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [h,mul_le_mul_of_nonneg_right Signal.log_two_lb
      (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast (div_le_iff₀ (by positivity : 0 < (b:ℝ))).mp hs

theorem near (A B C : Matrix X Y ℝ) : mass (A-B) ≤ 2*(mass (A-C)+mass (B-C)) := by
  rw [mass_sum,mass_sum,mass_sum,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  simp only [Matrix.sub_apply]
  linarith only [sq_nonneg (A i j+B i j - 2*C i j)]

end LogRank.StatePick
