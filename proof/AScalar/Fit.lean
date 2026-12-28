module

public import AScalar.Sixth

/-! MEAN-PAIR. The three necessary rows follow from an honest fifth product and an arbitrary linear readout. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


def FitsPair (H M D : ℝ[X]) (d e z : ℝ) :=
  (entry H d e z).Fits D (tailR M D) (qa M D) (qb M D)

lemma fit_data (hh : Centered 8 H) (hm : Centered 16 M) (hd : Centered 12 D)
    (h₄ : D-H*quart d e ∈ thin 0) (hf : f ∈ E)
    (h₅ : M-(D+C z*H+f)*quart a b ∈ addRow (addRow E H) D) :
    resR M D = 0 ∧ qa M D = a ∧ qb M D = b ∧ FitsPair H M D d e z := by
  obtain ⟨g,hg,μ,he⟩ := splitRow h₅
  rw [smul_eq_C_mul] at he
  let Q := quart a b + C (μ+z)
  let Y := H*quart a b-D
  have hlow : M-D*Q-C z*Y ∈ thin 0 := by
    rw [show M-D*Q-C z*Y = f*quart a b+g by
      unfold Q Y
      rw [map_add]
      linear_combination he]
    exact (thin 0).add_mem (quart_thin hf _ _) (oct_thin hh hg)
  have hr : (M-D*Q).natDegree ≤ 10 := by
    have ht := (thin_iff.mp hlow).1
    have hu : (C z*Y).natDegree ≤ 10 :=
      (natDegree_C_mul_le ..).trans (high_diff (mul_high hh _ _) hd)
    simpa only [sub_add_cancel] using
      (natDegree_add_le (M-D*Q-C z*Y) (C z*Y)).trans (max_le (ht.trans (by decide : 8 ≤ 10)) hu)
  have hQ := quotient_unique hm.toTop hd.toTop (by decide) (hr.trans_lt (by decide))
  have hR : resR M D = 0 := by
    rw [resR,hQ]
    exact coeff_eq_zero_of_natDegree_lt (hr.trans_lt (by decide))
  have ha : qa M D = a := by norm_num [qa,hQ,Q,quart,coeff_X_pow]
  have hb : qb M D = b := by norm_num [qb,hQ,Q,quart,coeff_X_pow]
  refine ⟨hR,ha,hb,?_⟩
  rw [FitsPair,ha,hb,tailR,clean_fixed hR,hQ]
  exact rows_fit hh h₄ hlow

lemma fit_space (hh : Centered 8 H) (h : FitsPair H M D d e z)
    (ho : OpenRows D (tailR M D) (qa M D) (qb M D)) :
    prefixH M D = reduced H ∧ supplied M D = addRow (addRow E H) D := by
  have hx : prefixH M D = reduced H := by
    rw [prefixH,←Recipe.Fits.unique h ho]
    rfl
  exact ⟨hx,by rw [supplied,hx,sameRow (reduced_mod hh)]⟩

lemma fit_guard (h : FitsPair H M D d e z)
    (ha : qa M D ≠ d) (hb : qb M D ≠ e) (hz : z ≠ 0)
    (hl : residue H d e ≠ 0) (hq : residue H (qa M D) (qb M D) ≠ 0) :
    guarded M D := by
  unfold FitsPair at h
  have i := h.rten
  have j := h.rnine
  rw [h.ten] at i
  rw [h.nine] at j
  simp only [entry,add_sub_add_left_eq_sub] at i j
  have hi := ne_of_eq_of_ne i (mul_ne_zero hz (sub_ne_zero.mpr ha))
  have hj := ne_of_eq_of_ne j (mul_ne_zero hz (sub_ne_zero.mpr hb))
  have hp := ne_of_eq_of_ne h.pivot_eq (mul_ne_zero (mul_ne_zero two_ne_zero hi) hj)
  have ho : OpenRows D (tailR M D) (qa M D) (qb M D) :=
    ⟨hi,hj,right_ne_zero_of_mul hp⟩
  refine ⟨ho,?_,?_⟩
  · rw [←h.unique ho]
    simp only [entry,Recipe.oct,stem_residue];exact hl
  rw [←h.unique ho]
  simp only [entry,Recipe.oct,stem_residue];exact hq

end
end MultiplicationBudget.AScalar
