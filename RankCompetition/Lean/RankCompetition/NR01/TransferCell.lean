module

public import RankCompetition.NR01.Transfer
public import RankCompetition.NR01.TransferIntegral

/-! Apply the half-plane inequality to the two staggered polygon grids.
The resulting logarithmic lower bound applies to all factorizations of
the actual regular polygon slack matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset

namespace RankCompetition.NR01.Transfer

variable {n r : ℕ} {a b : Fin n → ℝ}

def positiveSet (a : Fin n → ℝ) := Finset.univ.filter fun i => 0 < a i

lemma mem_positiveSet (i : Fin n) : i ∈ positiveSet a ↔ 0 < a i := by simp [positiveSet]

lemma zero_of_notMem (ha : ∀ i, 0 ≤ a i) {i : Fin n} (hi : i ∉ positiveSet a) :
    a i = 0 :=
  le_antisymm (le_of_not_gt (fun h => hi ((mem_positiveSet i).mpr h))) (ha i)

def grid (a : Fin n → ℝ) (ha : (positiveSet a).Nonempty) (s : ℝ) : Profile n where
  idx := positiveSet a
  center := fun i => (i.val:ℝ) + s
  ht := a
  nonempty := ha
  positive := fun i hi => (mem_positiveSet i).mp hi
  separate := by
    intro i _ j _ h
    rcases lt_or_gt_of_ne h with e | e
    · have h₁ : (i.val:ℝ) + 1 ≤ j.val := by exact_mod_cast e
      linarith [neg_le_abs ((i.val:ℝ)+s-(j.val+s))]
    have h₁ : (j.val:ℝ) + 1 ≤ i.val := by exact_mod_cast e
    linarith [le_abs_self ((i.val:ℝ)+s-(j.val+s))]

lemma grid_bounded (ha : (positiveSet a).Nonempty) {s : ℝ} (hs : 0 ≤ s) (he : s ≤ 1) :
    (grid a ha s).bounded := by
  intro i
  have hp : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  change |(i.val:ℝ)+s| ≤ n
  rw [abs_of_nonneg (by positivity)]
  linarith

lemma positive_disjoint
    (h : ∀ i j : Fin n, a i * b j ≤ (max 0 (gap i j-1))^2) :
    Disjoint (positiveSet a) (positiveSet b) := by
  apply Finset.disjoint_left.mpr
  intro i ha hb
  have he : gap i i = 1/2 := by
    unfold gap
    rw [add_sub_cancel_left,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have hu := h i i
  rw [he,max_eq_left (by norm_num : (1:ℝ)/2-1 ≤ 0)] at hu
  norm_num at hu
  exact (mul_pos ((mem_positiveSet _).mp ha) ((mem_positiveSet _).mp hb)).not_ge hu

lemma restricted_sum (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    (∑ i, ∑ j, a i * b j * cellCost (gap i j)) =
    ∑ i ∈ positiveSet a, ∑ j ∈ positiveSet b, a i * b j * cellCost (gap i j) := by
  symm
  calc
    _ = ∑ i ∈ positiveSet a, ∑ j, a i * b j * cellCost (gap i j) := by
      refine sum_congr rfl fun i _ => Finset.sum_subset (subset_univ _) ?_
      intro j _ hj
      simp [zero_of_notMem hb hj]
    _ = _ := by
      refine Finset.sum_subset (subset_univ _) ?_
      intro i _ hi
      simp [zero_of_notMem ha hi]

theorem cell_bound : CellBound constant := by
  intro n a b ha hb h
  rw [restricted_sum ha hb]
  have hp := constant_pos
  by_cases hu : (positiveSet a).Nonempty
  · by_cases hv : (positiveSet b).Nonempty
    · let u := grid a hu (1/2)
      let v := grid b hv 0
      have hg (i j : Fin n) : |u.center i - v.center j| = gap i j := by
        simp [u,v,grid,gap]
      have he : u.admissible v := by
        intro i _ j _
        rw [hg]
        exact h i j
      have hc : (u.idx.card + (v.idx.card:ℝ)) ≤ n := by
        have ht := Finset.card_le_univ ((positiveSet a) ∪ (positiveSet b))
        rw [Finset.card_union_of_disjoint (positive_disjoint h), Fintype.card_fin] at ht
        exact_mod_cast ht
      have ht := Profile.integral_bound he
        (grid_bounded hu (by norm_num) (by norm_num)) (grid_bounded hv le_rfl zero_le_one)
      have hw : u.interaction v =
          ∑ i ∈ positiveSet a, ∑ j ∈ positiveSet b, a i * b j * cellCost (gap i j) := by
        unfold Profile.interaction Profile.weightAt
        simp_rw [hg]
        rfl
      rw [← hw, mul_comm constant]
      exact ht.trans (mul_le_mul_of_nonneg_right hc hp.le)
    rw [Finset.not_nonempty_iff_eq_empty.mp hv]
    simp only [sum_empty,sum_const_zero]
    positivity
  rw [Finset.not_nonempty_iff_eq_empty.mp hu,sum_empty]
  positivity

lemma coefficient : 2/constant = (√325 + 1)/9 := by
  have hp := constant_pos
  apply (div_eq_iff hp.ne').mpr
  unfold constant
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 325)]

/-- An unconditional finite estimate with a free choice of cutoff. -/
theorem finite_lower {M : ℝ} (hM : 2 ≤ M) (hn : M ≤ (n:ℝ))
    (hf : Factors (slack n) r) :
    2*log n - 4 - log 2 - π^2 - 2*log (M+1) ≤
      r * (constant * inflation M + 4 * cutoff n M) :=
  finite_transfer cell_bound hM hn hf

/-- The coefficient is `(√325+1)/9`, approximately `2.1142`. -/
theorem logarithmic_lower (hn : 16 ≤ log n) (hf : Factors (slack n) r) :
    (√325 + 1)/9 * (log n - (3/2)*log (log n)) - offset constant ≤ r := by
  rw [← coefficient]
  exact effective_transfer cell_bound constant_pos hn hf

end RankCompetition.NR01.Transfer
