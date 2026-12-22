module

public import StructureCompetition.CubicMenus.Excess
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Uniform initial segments of a decreasing mass vector

A drop after index k produces an initial segment of length k+1.
The barycentric coefficients are nonzero only at genuine drops.
-/
@[expose] public section

namespace StructureCompetition.CubicMenus

variable {n : ℕ} {x : Fin n → ℝ} {b t : ℝ}

noncomputable def atOrZero (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  if h : k < n then x ⟨k,h⟩ else 0

noncomputable def stepDrop (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  x k - atOrZero x (k.val + 1)

lemma drop_nonneg (hx : Antitone x) (h0 : ∀ i, 0 ≤ x i) (k : Fin n) :
    0 ≤ stepDrop x k := by
  rw [stepDrop,sub_nonneg,atOrZero]
  split
  · exact hx (Fin.mk_le_mk.mpr (Nat.le_succ _))
  · exact h0 k

lemma positive_of_drop (h0 : ∀ i, 0 ≤ x i) {k : Fin n} (hk : 0 < stepDrop x k) :
    0 < x k := by
  have h : 0 ≤ atOrZero x (k.val+1) := by
    unfold atOrZero
    split
    · apply h0
    · exact le_rfl
  exact h.trans_lt (sub_pos.mp hk)

lemma drop_sum (x : Fin n → ℝ) (i : Fin n) :
    (∑ k : Fin n, if i ≤ k then stepDrop x k else 0) = x i := by
  let f := atOrZero x
  have hterm (k : Fin n) : (if i ≤ k then stepDrop x k else 0) =
      if i.val ≤ k.val then f k.val - f (k.val+1) else 0 := by
    simp only [Fin.le_def,stepDrop,show f k.val = x k from dite_eq_left k.isLt]
    rfl
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => if i.val ≤ k then f k - f (k+1) else 0),
    ← Finset.sum_filter,← Nat.Ico_zero_eq_range,Finset.Ico_filter_le,Nat.zero_max]
  have ht := Finset.sum_Ico_sub (fun k => -f k) i.isLt.le
  simp only [neg_sub_neg] at ht
  rw [ht]
  simp [f,atOrZero,i.isLt]

lemma drop_total (x : Fin n → ℝ) :
    (∑ k : Fin n, ((k.val:ℝ)+1)*stepDrop x k) = ∑ i, x i := by
  calc
    _ = ∑ k : Fin n, ∑ i : Fin n, if i ≤ k then stepDrop x k else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      have he : Finset.univ.filter (fun i => i ≤ k) = Finset.Iic k := by ext; simp
      rw [← Finset.sum_filter,he,Finset.sum_const,Fin.card_Iic,nsmul_eq_mul]
      push_cast
      rfl
    _ = _ := by rw [Finset.sum_comm]; simp only [drop_sum]

noncomputable def prefixWeight (x : Fin n → ℝ) (k : Fin n) : ℝ :=
  ((k.val:ℝ)+1)*stepDrop x k / (∑ i, x i)

noncomputable def prefixPoint (s : ℝ) (k i : Fin n) : ℝ :=
  if i ≤ k then s / ((k.val:ℝ)+1) else 0

lemma weight_nonneg (hx : Antitone x) (h0 : ∀ i, 0 ≤ x i) (k : Fin n) :
    0 ≤ prefixWeight x k :=
  div_nonneg (mul_nonneg (by positivity) (drop_nonneg hx h0 k))
    (Finset.sum_nonneg fun i _ => h0 i)

lemma weight_sum (hs : 0 < ∑ i, x i) : ∑ k, prefixWeight x k = 1 := by
  unfold prefixWeight
  rw [← Finset.sum_div,drop_total,div_self hs.ne']

lemma prefix_reconstruct (hs : 0 < ∑ i, x i) (i : Fin n) :
    ∑ k, prefixWeight x k * prefixPoint (∑ j, x j) k i = x i := by
  refine Eq.trans (Finset.sum_congr rfl ?_) (drop_sum x i)
  intro k _
  unfold prefixWeight prefixPoint
  split
  · have ht : 0 < (k.val:ℝ)+1 := by positivity
    field_simp
  · rw [mul_zero]

end StructureCompetition.CubicMenus
