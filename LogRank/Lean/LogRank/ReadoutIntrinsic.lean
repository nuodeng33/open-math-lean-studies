module

public import LogRank.ReadoutLimit

/-! A quantitative lower bound on the monograph's actual minimax error and a deterministic protocol in the small-error regime. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

variable [Fintype X] [Nonempty X] [Fintype Y]

theorem square_estimate (f : X → Y → Bool) (ha : 16 ≤ a) (hb : 2 ≤ b)
    (hj : 1 ≤ j) :
    ((1/2-cost f a b j)*gap f j)^2 * log a ≤
      4 * a * (commMatrix f).rank * log (b+1) := by
  have hp : 0 < a := by linarith
  have hc := (capacity f ha hb hj).1
  unfold factor at hc
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at hc
  linarith only [hc]

theorem competition (f : X → Y → Bool) (ha : 16 ≤ a) (hb : 2 ≤ b)
    (hj : 1 ≤ j) (h : 4*a*(commMatrix f).rank*log (b+1) <
      ((1/2-t)*gap f j)^2*log a) (ht : t ≤ 1/2) :
    W_inf (profiles (Y := Y) (a := a) (b := b)) (Mail.rows f) = 0 ∧
    t < cost f a b j ∧
    t < Gamma (profiles (Y := Y) (a := a) (b := b)) (Mail.rows f) := by
  have ha' : 1 ≤ a := by linarith
  have h₀ := adaptive f ha' hb
  have he : t < cost f a b j := by
    by_contra! he
    apply (h.trans_le ?_).not_ge (square_estimate f ha hb hj)
    have hg : 0 ≤ gap f j := le_max_left _ _
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr ht) hg)
        (mul_le_mul_of_nonneg_right (sub_le_sub_left he _) hg) 2)
      (log_nonneg ha')
  refine ⟨h₀,he,?_⟩
  let _ := pool Y ha' hb
  unfold Gamma E_fixed
  rw [h₀,sub_zero]
  exact he.trans_le (W_antitone _ (Mail.rows_compact _) (Mail.rows_nonempty _) le_rfl hj)

theorem compression (f : X → Y → Bool) (ha : 16 ≤ a) (hb : 2 ≤ b)
    (hj : 1 ≤ j) (ht : cost f a b j < 1/2) :
    log (Fintype.card (Set.range f)) ≤ log j + 1 +
      2 * log ((commMatrix f).rank + 1 : ℝ) * log (b+1) / factor a (cost f a b j) := by
  let r := (commMatrix f).rank
  have hr : 0 < (r:ℝ)+1 := by positivity
  have hu : 1/(r+1:ℝ) ≤ 1 := (one_div_le_one_div_of_le zero_lt_one (by simp)).trans_eq
    (one_div_one (G := ℝ))
  have hc := (capacity f ha hb hj).2 (1/(r+1:ℝ)) (by positivity) hu
  rw [one_div_one_div] at hc
  have hg := factor_pos ha ht
  have hr₁ : (r:ℝ) * (1/(r+1:ℝ)) ≤ 1 := by
    rw [mul_one_div, div_le_one hr];simp
  have hgap : log (Fintype.card (Set.range f)) - log j ≤ gap f j := le_max_right _ _
  apply le_of_mul_le_mul_left _ hg
  simp only [mul_add,mul_one, mul_div_cancel₀ _ hg.ne']
  unfold r at *
  linarith only [mul_le_mul_of_nonneg_left hgap hg.le,
    mul_le_mul_of_nonneg_left hr₁ hg.le,hc]

theorem protocol (f : X → Y → Bool) (ha : 16 ≤ a) (hb : 2 ≤ b)
    (hj : 1 ≤ j) (ht : cost f a b j < 1/2)
    (hn : log j + 1 + 2 * log ((commMatrix f).rank + 1 : ℝ) * log (b+1) /
      factor a (cost f a b j) ≤ (n:ℝ)*log 2) :
    detCommComplexity f ≤ n+1 := by
  apply Computes.cost_le
  apply computes_row_count
  by_contra! h
  have ht' := log_lt_log (by positivity : (0:ℝ) < 2^n)
    (show (2:ℝ)^n < Fintype.card (Set.range f) by exact_mod_cast h)
  rw [log_pow] at ht'
  exact ht'.not_ge ((compression f ha hb hj ht).trans hn)

end LogRank.Readout
