module

public import LogRank.HalveFlowBase

/-! Choose a dyadic number of directions with a common lower bound for the mass of each. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.HalveFlow

open Finset Matrix Real Angle Moment
open scoped Classical

variable {L : Type}

private def cap (s : Finset L) (w : L → ℝ) (b : ℝ) (n : ℕ) :=
  ∑ i ∈ s, min (w i) (b / 2^n)

private theorem edge (s : Finset L) (w : L → ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ)
    (h : (s.filter fun i => b / 2^(n+1) ≤ w i).card ≤ 2^(n+1)) :
    cap s w b n ≤ cap s w b (n+1) + 2*b := by
  let S := s.filter fun i => b / 2^(n+1) ≤ w i
  have hd : ∑ i ∈ s, (if b / 2^(n+1) ≤ w i then b / 2^n else 0) ≤ 2*b := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have ha : (S.card:ℝ) ≤ (2:ℝ)^(n+1) := by
      exact_mod_cast (show S.card ≤ 2^(n+1) from h)
    refine (mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ b / 2^n)).trans_eq ?_
    rw [pow_succ', mul_assoc, mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0)]
  unfold cap
  refine le_trans ?_ (add_le_add le_rfl hd)
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  split
  · rename_i hi
    exact (min_le_right _ _).trans (le_add_of_nonneg_left
      (le_min ((by positivity : 0 ≤ b/2^(n+1)).trans hi) (by positivity)))
  rename_i hi
  rw [min_eq_left (le_of_not_ge hi),add_zero]
  exact min_le_left _ _

private theorem total (s : Finset L) (w : L → ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ)
    (h : ∀ j ≤ n, (s.filter fun i => b / 2^j ≤ w i).card < 2^j) :
    ∑ i ∈ s, w i ≤ cap s w b n + 2*(n:ℝ)*b := by
  induction n with
  | zero =>
    have hw (i : L) (hi : i ∈ s) : w i ≤ b := by
      by_contra! hu
      have hc := h 0 le_rfl
      simp only [pow_zero, div_one] at hc
      exact (not_le.mpr hc) (card_pos.mpr ⟨i,mem_filter.mpr ⟨hi,hu.le⟩⟩)
    simp only [cap,pow_zero,div_one,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    exact le_of_eq (sum_congr rfl fun i hi => (min_eq_left (hw i hi)).symm)
  | succ n ih =>
    have h₀ := ih (fun j hj => h j (Nat.le_succ_of_le hj))
    have h₁ := edge s w hb n (h _ le_rfl).le
    push_cast
    linarith only [h₀,h₁]

theorem bin_exists (s : Finset L) (w : L → ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ)
    (hn : s.card ≤ 2^n) (hm : (1 + 2*(n:ℝ))*b < ∑ i ∈ s, w i) :
    ∃ j ≤ n, ∃ e : Fin (2^j) ↪ L,
      ∀ i, e i ∈ s ∧ b ≤ (2:ℝ)^j * w (e i) := by
  have he : ∃ j ≤ n, 2^j ≤ (s.filter fun i => b / 2^j ≤ w i).card := by
    by_contra! h
    have ht := total s w hb n h
    have hc : cap s w b n ≤ b := by
      unfold cap
      refine (sum_le_sum (fun i (_ : i ∈ s) => min_le_right (w i) (b / 2^n))).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hs : (s.card:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast hn
      exact (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ b / 2^n)).trans_eq
        (mul_div_cancel₀ _ (by positivity : (2:ℝ)^n ≠ 0))
    linarith only [ht,hc,hm]
  obtain ⟨j,hj,hc⟩ := he
  let S := s.filter fun i => b / 2^j ≤ w i
  have hh : Fintype.card (Fin (2^j)) ≤ Fintype.card (↥S) := by
    rw [Fintype.card_fin,Fintype.card_coe]
    exact hc
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hh
  refine ⟨j,hj,f.trans (Function.Embedding.subtype _),fun i => ?_⟩
  obtain ⟨hi,hw⟩ := mem_filter.mp (f i).property
  refine ⟨hi,?_⟩
  rw [mul_comm]
  exact (div_le_iff₀ (by positivity)).mp hw

end LogRank.HalveFlow
