import IsoFactors

/-! Recovering the integer coordinates on one fibre of the detachment map. -/
namespace Iso
open IsoMukai
variable {I R : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup R] [Module ℤ R]
  (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ) (s d : ℤ)

variable (t : I) (σ : Matching I)

theorem legs_factor (sym : ∀ u v, B u v = B v u) (ht : σ.val t ≠ t) (x : I → L R) :
    legs B σ x = legs B (detach t σ) x * pair B (x (σ.val t)) (x t) := by
  have hn : min t (σ.val t) ∉ edges (detach t σ) := by
    rcases min_choice t (σ.val t) with e|e <;> simp [e]
  unfold legs
  rw [edge_split t σ ht, Finset.prod_insert hn, mul_comm]
  congr 1
  · apply Finset.prod_congr rfl
    intro i hi
    have h₁ : i ≠ t := fun h => (mem_edges.mp hi).ne (by rw [h, detach_fixed])
    have h₂ : i ≠ σ.val t := fun h => (mem_edges.mp hi).ne (by rw [h, detach_mate])
    rw [detach_other t σ h₁ h₂]
  · rcases lt_or_gt_of_ne ht with h|h
    · simp [min_eq_right h.le]
    · rw [min_eq_left h.le, pair_sym B sym]

omit [AddCommGroup R] [Module ℤ R] in
theorem singles_factor (ht : σ.val t ≠ t) (x : I → L R) :
    singles s d (detach t σ) x =
    divH s d (x t) * (divH s d (x (σ.val t)) * singles s d σ x) := by
  have ht' : σ.val t ∉ gaps σ := by simpa only [mem_gaps, twice] using ht
  have hm : t ∉ insert (σ.val t) (gaps σ) := by simp [ht.symm]
  unfold singles
  rw [gap_split, Finset.prod_insert hm, Finset.prod_insert ht']

theorem test_weight (sym : ∀ u v, B u v = B v u) (x : I → L R)
    (hx : ∀ i, (x i).1 = 0) :
    starDiagram B s d t σ x = (if σ.val t = t then 1 else s) * diagram B s d σ x := by
  by_cases ht : σ.val t = t
  · rw [factor_when_fixed B s d t σ ht, diagram, singles,
        ← Finset.prod_erase_mul _ _ (mem_gaps.mpr ht.symm)]
    simp only [ite_eq_left ht, one_mul, divH, hx t, zero_mul, zero_add, mul_assoc]
  · rw [factor_when_paired B s d t σ ht, diagram, legs_factor B t σ sym ht,
        ite_eq_right ht, phi_apply, pair, hx, hx]
    ring

theorem frozen_legs (ht : σ.val t = t) (x : I → L R) (z : L R) :
    legs B σ (Function.update x t z) = legs B σ x := by
  apply Finset.prod_congr rfl
  intro i hi
  have hn : i ≠ t := fun h => (mem_edges.mp hi).ne (by rw [h,ht])
  have hm : σ.val i ≠ t := fun h => hn (σ.property.injective (h.trans ht.symm))
  rw [Function.update_of_ne hn, Function.update_of_ne hm]

theorem test_fibre (x : I → L R) (hx : ∀ i, (x i).1 = 0) (xt : x t = (0,1,0)) :
    starDiagram B s d t σ (Function.update x t (1,0,0)) =
    (if σ.val t = t then d else 1) * diagram B s d (detach t σ) x := by
  by_cases ht : σ.val t = t
  · rw [factor_when_fixed B s d t σ ht, detach_eq t σ ht, frozen_legs B t σ ht,
        diagram, singles, ← Finset.prod_erase_mul _ _ (mem_gaps.mpr ht.symm)]
    have h : (∏ i ∈ (gaps σ).erase t, divH s d (Function.update x t (1, 0, 0) i)) =
       ∏ i ∈ (gaps σ).erase t, divH s d (x i) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
    rw [h, Function.update_self, xt, ite_eq_left ht]
    simp [divH, mul_comm]
  · rw [factor_when_paired B s d t σ ht, frozen_legs B t (detach t σ) (detach_fixed t σ),
        diagram, singles_factor s d t σ ht]
    have h : singles s d σ (Function.update x t (1,0,0)) = singles s d σ x := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ t := by
        rintro rfl
        exact ht (mem_gaps.mp hi).symm
      rw [Function.update_of_ne hne]
    rw [h, Function.update_self, Function.update_of_ne ht, xt, ite_eq_right ht, phi_apply]
    simp [divH, hx]
    ring

end Iso
