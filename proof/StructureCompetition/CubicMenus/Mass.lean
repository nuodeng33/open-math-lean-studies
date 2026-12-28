module

public import StructureCompetition.MatrixPolynomial.OperatorNorm
public import StructureCompetition.CubicMenus.Threshold

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

/-- Strict inequality at the band edges explains the subtraction after
the ceiling even when b^(-t) happens to be an integer. -/
noncomputable def outlierCap (n : ℕ) (b t : ℝ) : ℕ := min n (⌈b ^ (-t)⌉₊ - 1)

lemma outlierCap_le (n : ℕ) (b t : ℝ) : outlierCap n b t ≤ n := min_le_left _ _

theorem le_outlierCap_iff (hb : 0 < b) :
    N ≤ outlierCap n b t ↔ N ≤ n ∧ (N : ℝ)*b^t < 1 := by
  have hp := Real.rpow_pos_of_pos hb t
  have hpos := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hb (-t))
  unfold outlierCap
  rw [le_min_iff, ← lt_div_iff₀ hp, one_div, ← Real.rpow_neg hb.le, ← Nat.lt_ceil]
  omega

noncomputable def hiSlots (b : ℝ) (x : Fin n → ℝ) : Finset (Fin n) := {i | b < x i}
noncomputable def loSlots (b : ℝ) (x : Fin n → ℝ) : Finset (Fin n) := {i | x i < -b}

@[simp] lemma mem_hiSlots {x : Fin n → ℝ} {i : Fin n} :
    i ∈ hiSlots b x ↔ b < x i := by simp [hiSlots]
@[simp] lemma mem_loSlots {x : Fin n → ℝ} {i : Fin n} :
    i ∈ loSlots b x ↔ x i < -b := by simp [loSlots]

/-- This lemma only uses the t-mass, without an ordering restriction. -/
theorem outlier_count_le (hb : 0 < b) (ht : 0 < t) (x : Fin n → ℝ)
    (hx : ∑ i, |x i| ^ t ≤ 1) :
    (hiSlots b x).card + (loSlots b x).card ≤ outlierCap n b t := by
  let S := hiSlots b x ∪ loSlots b x
  have hd : Disjoint (hiSlots b x) (loSlots b x) := by
    simp only [Finset.disjoint_left,mem_hiSlots,mem_loSlots]
    intro i h₁ h₂
    linarith
  rw [← Finset.card_union_of_disjoint hd,le_outlierCap_iff hb]
  refine ⟨(Finset.card_le_univ S).trans (Fintype.card_fin _).le,?_⟩
  change (S.card : ℝ) * b^t < 1
  by_cases h : S.Nonempty
  · calc
      _ = ∑ _i ∈ S, b^t := by rw [Finset.sum_const,nsmul_eq_mul]
      _ < ∑ i ∈ S, |x i|^t := by
        refine Finset.sum_lt_sum_of_nonempty h ?_
        intro i hi
        apply Real.rpow_lt_rpow hb.le _ ht
        rcases Finset.mem_union.mp hi with hp | hn
        · exact (mem_hiSlots.mp hp).trans_le (le_abs_self _)
        · have hn' := mem_loSlots.mp hn
          exact lt_of_lt_of_le (by linarith) (neg_le_abs _)
      _ ≤ ∑ i, |x i| ^ t :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
      _ ≤ 1 := hx
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

theorem mass_le_one_iff (ht : 0 < t) (Y : HermitianMat 𝕜 n) :
    (∑ i, |Y.sortedEig i| ^ t) ≤ 1 ↔ schattenNorm t Y ≤ 1 := by
  unfold schattenNorm
  conv_rhs => rhs; rw [← Real.one_rpow (1 / t)]
  exact (Real.rpow_le_rpow_iff (by positivity) zero_le_one (by positivity)).symm

theorem outliers_on_ball (hb : 0 < b) (ht : 0 < t) {Y : HermitianMat 𝕜 n}
    (hY : schattenNorm t Y ≤ 1) :
    (hiSlots b Y.sortedEig).card + (loSlots b Y.sortedEig).card ≤ outlierCap n b t :=
  outlier_count_le hb ht _ ((mass_le_one_iff ht Y).mpr hY)

theorem cap_eq_order_iff (hb : 0 < b) (ht : 0 < t) (hn : 0 < n) :
    outlierCap n b t = n ↔ b < (n : ℝ) ^ (-(1/t)) := by
  have hn' : 0 < (n : ℝ) := by positivity
  rw [← (outlierCap_le n b t).ge_iff_eq,le_outlierCap_iff hb, and_iff_right le_rfl,
    mul_comm, ← lt_div_iff₀ hn', one_div,
    ← Real.rpow_lt_rpow_iff hb.le (Real.rpow_pos_of_pos hn' _).le ht,
    ← Real.rpow_mul hn'.le, neg_mul, one_div_mul_cancel ht.ne',Real.rpow_neg_one]

end StructureCompetition.CubicMenus
