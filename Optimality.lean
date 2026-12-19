module

public import Coding

@[expose] public section
noncomputable section
open Set Filter MeasureTheory Topology
open scoped RealInnerProductSpace
namespace Dictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m : ℕ} {U : Dict E m} {y : E} {z : Code m} {lam : ℝ}

variable {v : E}

theorem cs (x y : E) : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ :=
  (le_abs_self _).trans (abs_real_inner_le_norm _ _)

@[simp] theorem fit_add (U : Dict E m) (z w : Code m) :
    fit U (z + w) = fit U z + fit U w := by
  simp [fit, add_smul, Finset.sum_add_distrib]

@[simp] theorem mass_add (z w : Code m) : mass (z + w) = mass z + mass w := by
  simp [mass, Finset.sum_add_distrib]

@[simp] theorem fit_single (U : Dict E m) (j : Fin m) (t : ℝ) :
    fit U (Pi.single j t) = t • (U j : E) := by
  simp [fit, Pi.single_apply, ite_smul]

@[simp] theorem mass_single (j : Fin m) (t : ℝ) :
    mass (Pi.single j t) = t := by simp [mass, Pi.single_apply]

theorem shift_cost (j : Fin m) (t : ℝ) :
    cost lam y U (z + Pi.single j t) - cost lam y U z =
      t * (lam - ⟪y - fit U z, (U j : E)⟫) + t ^ 2 / 2 := by
  unfold cost
  rw [fit_add, fit_single, mass_add, mass_single, ← sub_sub y (fit U z), norm_sub_sq_real,
    real_inner_smul_right, norm_smul, unit_norm, Real.norm_eq_abs, mul_one, sq_abs]
  ring

theorem shift_nonneg (hz : 0 ≤ z) (j : Fin m) {t : ℝ} (ht : 0 ≤ z j + t) :
    0 ≤ z + Pi.single j t := by
  intro i
  by_cases h : i = j
  · subst i; simpa using ht
  simpa [Pi.single_apply, h] using hz i

def Feasible (lam : ℝ) (U : Dict E m) (v : E) : Prop := ∀ i, ⟪v, (U i : E)⟫ ≤ lam

def Tight (lam : ℝ) (U : Dict E m) (v : E) (z : Code m) : Prop :=
  ∀ i, 0 < z i → ⟪v, (U i : E)⟫ = lam

theorem kkt (hl : 0 < lam) (hz : Minimizes lam y U z) :
    Feasible lam U (y - fit U z) ∧ Tight lam U (y - fit U z) z := by
  have aux (j : Fin m) (t : ℝ) (ht : 0 ≤ z j + t) :
      0 ≤ t * (lam - ⟪y - fit U z, (U j : E)⟫) + t ^ 2 / 2 := by
    rw [← shift_cost]
    exact sub_nonneg.mpr (hz.2.trans_le (loss_le hl (shift_nonneg hz.1 j ht)))
  have h : Feasible lam U (y - fit U z) := by
    intro j
    by_contra! hn
    let t := ⟪y - fit U z, (U j : E)⟫ - lam
    have ht : 0 < t := sub_pos.mpr hn
    have hp := aux j t (add_nonneg (hz.1 j) ht.le)
    rw [← neg_sub, show ⟪y - fit U z, (U j : E)⟫ - lam = t from rfl] at hp
    nlinarith [sq_pos_of_pos ht]
  refine ⟨h, ?_⟩
  intro j hj
  refine (h j).eq_or_lt.resolve_right ?_
  intro hn
  let t := min (z j) (lam - ⟪y - fit U z, (U j : E)⟫)
  have ht : 0 < t := lt_min hj (sub_pos.mpr hn)
  have ht' : t ≤ lam - ⟪y - fit U z, (U j : E)⟫ := min_le_right _ _
  have hp := aux j (-t) (by rw [← sub_eq_add_neg]; exact sub_nonneg.mpr (min_le_left _ _))
  nlinarith [mul_le_mul_of_nonneg_left ht' ht.le, sq_pos_of_pos ht]

def dual (y v : E) : ℝ := ⟪v, y⟫ - ‖v‖^2 / 2

theorem gap :
    cost lam y U z - dual y v = ‖y - fit U z - v‖ ^ 2 / 2 +
      ∑ i, z i * (lam - ⟪v, (U i : E)⟫) := by
  unfold cost dual
  rw [norm_sub_sq_real (y - fit U z) v, real_inner_comm v (y - fit U z), inner_sub_right]
  simp only [fit, mass, inner_sum, real_inner_smul_right, mul_sub, Finset.sum_sub_distrib,
    ← Finset.sum_mul]
  ring

theorem gap_nonneg (hz : 0 ≤ z) (hv : ∀ i, 0 < z i → ⟪v, (U i : E)⟫ ≤ lam) :
    dual y v ≤ cost lam y U z := by
  rw [← sub_nonneg, gap]
  refine add_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
  rcases (show 0 ≤ z i from hz i).eq_or_lt with h|h
  · rw [← h, zero_mul]
  exact mul_nonneg h.le (sub_nonneg.mpr (hv i h))

theorem dual_le_loss (hl : 0 < lam) (hv : Feasible lam U v) : dual y v ≤ loss lam y U := by
  obtain ⟨z,hz,he⟩ := min_exists hl y U
  exact (gap_nonneg hz (fun i _ => hv i)).trans_eq he

theorem gap_zero (hz : 0 ≤ z) (hv : Feasible lam U v) :
    cost lam y U z = dual y v ↔ y - fit U z = v ∧ Tight lam U v z := by
  have h (i : Fin m) (_ : i ∈ Finset.univ) : 0 ≤ z i * (lam - ⟪v, (U i : E)⟫) :=
    mul_nonneg (hz i) (sub_nonneg.mpr (hv i))
  rw [← sub_eq_zero, gap, add_eq_zero_iff_of_nonneg (by positivity) (Finset.sum_nonneg h),
    Finset.sum_eq_zero_iff_of_nonneg h]
  constructor
  · rintro ⟨h₁, h₂⟩
    have hn : ‖y - fit U z - v‖ = 0 := by nlinarith [sq_nonneg ‖y - fit U z - v‖]
    refine ⟨sub_eq_zero.mp (norm_eq_zero.mp hn), fun i hi => ?_⟩
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (h₂ i (Finset.mem_univ i))).resolve_left hi.ne')).symm
  · rintro ⟨h₁,h₂⟩
    refine ⟨by simp [h₁], fun i _ => ?_⟩
    rcases (show 0 ≤ z i from hz i).eq_or_lt with h|h
    · rw [← h, zero_mul]
    simp [h₂ i h]

theorem dual_eq (hl : 0 < lam) (hz : Minimizes lam y U z) :
    dual y (y - fit U z) = loss lam y U := by
  obtain ⟨hv,ht⟩ := kkt hl hz
  exact ((gap_zero hz.1 hv).mpr ⟨rfl,ht⟩).symm.trans hz.2

theorem kkt_iff (hl : 0 < lam) (hz : 0 ≤ z) :
    Minimizes lam y U z ↔ Feasible lam U (y - fit U z) ∧ Tight lam U (y - fit U z) z := by
  refine ⟨kkt hl, fun ⟨hv, ht⟩ => ⟨hz, le_antisymm ?_ (loss_le hl hz)⟩⟩
  exact ((gap_zero hz hv).mpr ⟨rfl,ht⟩).trans_le (dual_le_loss hl hv)

theorem unique_fit {w : Code m} (hl : 0 < lam) (hz : Minimizes lam y U z)
    (hw : Minimizes lam y U w) : fit U z = fit U w := by
  have he := (gap_zero (y := y) hz.1 (kkt hl hw).1).mp (hz.2.trans (dual_eq hl hw).symm)
  exact sub_right_inj.mp he.1

theorem residual_le (hl : 0 < lam) (hz : Minimizes lam y U z) : ‖y - fit U z‖ ≤ ‖y‖ := by
  have h := hz.2.trans_le (loss_le_zero hl)
  unfold cost at h
  nlinarith [mul_nonneg hl.le (mass_nonneg hz.1), norm_nonneg y]

theorem loss_sub_le {x : E} (hl : 0 < lam) :
    loss lam y U - loss lam x U ≤ ‖y‖ * ‖y - x‖ := by
  obtain ⟨z,hz⟩ := min_exists hl y U
  have h := dual_le_loss (y := x) hl (kkt hl hz).1
  rw [← dual_eq hl hz]
  refine (sub_le_sub_left h _).trans ?_
  unfold dual
  rw [sub_sub_sub_cancel_right, ← inner_sub_right]
  exact (cs _ _).trans (mul_le_mul_of_nonneg_right (residual_le hl hz) (norm_nonneg _))

theorem loss_lipschitz {x : E} (hl : 0 < lam) :
    |loss lam y U - loss lam x U| ≤ max ‖y‖ ‖x‖ * ‖y - x‖ := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact (loss_sub_le hl).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  rw [norm_sub_rev]
  exact (loss_sub_le hl).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Dictionary
