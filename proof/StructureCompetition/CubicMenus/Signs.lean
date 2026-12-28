module

public import StructureCompetition.CubicMenus.ClipDistance
public import StructureCompetition.CubicMenus.Cost

@[expose] public section

namespace StructureCompetition.CubicMenus

open StructureCompetition.MatrixPolynomial OddPosLeadPoly
open scoped Matrix.Norms.L2Operator
variable {𝕜 : Type*} [RCLike 𝕜] {n N : ℕ} {a b t : ℝ}

/-- Each side of the spectrum is put in decreasing order of size. -/
noncomputable def positiveMass (t : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (x i.rev) 0 ^ t

noncomputable def negativeMass (t : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  max (-x i) 0 ^ t

variable {x : Fin n → ℝ} {w : ℝ} {p q : ℕ}

lemma positiveMass_nonneg (t : ℝ) (x : Fin n → ℝ) (i : Fin n) : 0 ≤ positiveMass t x i :=
  Real.rpow_nonneg (le_max_right _ _) _

lemma negativeMass_nonneg (t : ℝ) (x : Fin n → ℝ) (i : Fin n) : 0 ≤ negativeMass t x i :=
  Real.rpow_nonneg (le_max_right _ _) _

lemma positiveMass_anti (ht : 0 ≤ t) (hx : Monotone x) : Antitone (positiveMass t x) := by
  intro i j hij
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (hx (Fin.rev_le_rev.mpr hij))) ht

lemma negativeMass_anti (ht : 0 ≤ t) (hx : Monotone x) : Antitone (negativeMass t x) := by
  intro i j hij
  exact Real.rpow_le_rpow (le_max_right _ _) (max_le_max_right 0 (neg_le_neg (hx hij))) ht

theorem split_mass (ht : 0 < t) (x : Fin n → ℝ) :
    (∑ i, positiveMass t x i) + (∑ i, negativeMass t x i) = ∑ i, |x i|^t := by
  have he : ∑ i, positiveMass t x i = ∑ i, max (x i) 0 ^ t :=
    Equiv.sum_comp Fin.revPerm (fun i => max (x i) 0 ^ t)
  rw [he,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold negativeMass
  rcases le_total 0 (x i) with h|h
  · rw [abs_of_nonneg h,max_eq_left h,max_eq_right (neg_nonpos.mpr h),Real.zero_rpow ht.ne',add_zero]
  · rw [abs_of_nonpos h,max_eq_right h,max_eq_left (neg_nonneg.mpr h),Real.zero_rpow ht.ne',zero_add]

lemma excessMass_max (hb : 0 ≤ b) (ht : 0 < t) (y : ℝ) :
    excessMass b t (max y 0 ^ t) = max (y-b) 0 ^ t := by
  rw [excessMass_power ht (le_max_right _ _)]
  rcases le_total 0 y with h|h
  · rw [max_eq_left h]
  · rw [max_eq_right h,max_eq_right (by linarith : 0-b ≤ 0),
      max_eq_right (by linarith : y-b ≤ 0)]

theorem highTail_energy (hb : 0 ≤ b) (ht : 0 < t) (x : Fin n → ℝ) (p : ℕ) :
    highTail b t x p = tailEnergy b t p (positiveMass t x) := by
  unfold highTail tailEnergy
  rw [Finset.sum_filter,Finset.sum_filter]
  rw [← Equiv.sum_comp Fin.revPerm
    (fun i : Fin n => if i.val < n-p then max (x i-b) 0 ^ t else 0)]
  apply Finset.sum_congr rfl
  intro i _
  have h : (Fin.revPerm i).val < n-p ↔ p ≤ i.val := by
    change i.rev.val < n-p ↔ _
    rw [Fin.val_rev]
    omega
  simp only [h,positiveMass,excessMass_max hb ht]
  rfl

theorem lowTail_energy (hb : 0 ≤ b) (ht : 0 < t) (x : Fin n → ℝ) (q : ℕ) :
    lowTail b t x q = tailEnergy b t q (negativeMass t x) := by
  simp only [lowTail,tailEnergy,negativeMass,excessMass_max hb ht]

lemma positive_at_slot (ht : 0 < t) {i : Fin n} (h : 0 < positiveMass t x i) :
    0 < x i.rev := by
  by_contra! hn
  rw [positiveMass,max_eq_right hn,Real.zero_rpow ht.ne'] at h
  exact lt_irrefl _ h

lemma negative_at_slot (ht : 0 < t) {i : Fin n} (h : 0 < negativeMass t x i) :
    x i < 0 := by
  by_contra! hn
  rw [negativeMass,max_eq_right (neg_nonpos.mpr hn),Real.zero_rpow ht.ne'] at h
  exact lt_irrefl _ h

lemma highTail_anti (b t : ℝ) (x : Fin n → ℝ) : Antitone (highTail b t x) := by
  intro p q hpq
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2.trans_le
      (Nat.sub_le_sub_left hpq _)⟩
  · exact fun _ _ _ => Real.rpow_nonneg (le_max_right _ _) _

lemma lowTail_anti (b t : ℝ) (x : Fin n → ℝ) : Antitone (lowTail b t x) := by
  intro p q hpq
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpq.trans (Finset.mem_filter.mp hi).2⟩
  · exact fun _ _ _ => Real.rpow_nonneg (le_max_right _ _) _

lemma highTail_nonneg (b t : ℝ) (x : Fin n → ℝ) (p : ℕ) : 0 ≤ highTail b t x p :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_max_right _ _) _

lemma lowTail_nonneg (b t : ℝ) (x : Fin n → ℝ) (q : ℕ) : 0 ≤ lowTail b t x q :=
  Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (le_max_right _ _) _

end StructureCompetition.CubicMenus
