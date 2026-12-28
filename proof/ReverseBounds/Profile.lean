module

public import ReverseBounds.Band

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open MeasureTheory Set

def Density (y : ℝ) (f : ℝ → ℝ) : Prop := f = 0 ∨ ∃ x ∈ Icc (0:ℝ) 1, f = strip y x

def overlap (f g : ℝ → ℝ) := ∫ t, f t * g t

variable {x y u v t : ℝ} {f g : ℝ → ℝ}

theorem strip_density (y : ℝ) (h : x ∈ Icc (0:ℝ) 1) : Density y (strip y x) :=
  Or.inr ⟨x,h,rfl⟩

lemma Density.integrable (h : Density y f) : Integrable f := by
  rcases h with rfl|⟨x,_,rfl⟩
  · exact integrable_zero _ _ _
  exact strip_integrable ..

lemma Density.bounds (h : Density y f) (t : ℝ) : 0 ≤ f t ∧ f t ≤ 1 := by
  rcases h with rfl|⟨x,_,rfl⟩
  · simp
  exact strip_bounds ..

lemma Density.area (h : Density y f) : (∫ t, f t) ≤ 1 := by
  rcases h with rfl|⟨x,hx,rfl⟩
  · simp
  exact (strip_mass _ hx).le

lemma Density.late (h : Density y f) (ht : y < t) : f t = 0 := by
  rcases h with rfl|⟨x,_,rfl⟩
  · rfl
  exact strip_late _ ht

lemma Density.product (h : Density y f) (g : ℝ → ℝ) (hg : Integrable g) :
    Integrable (fun t => f t * g t) := by
  apply hg.bdd_mul (c := 1) h.integrable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_eq_abs,abs_of_nonneg (h.bounds _).1]
    exact (h.bounds _).2

lemma Density.overlap_le (hf : Density y f) (hg : Density v g) : overlap f g ≤ 1 := by
  refine (integral_mono (hf.product g hg.integrable) hf.integrable ?_).trans hf.area
  intro t
  exact mul_le_of_le_one_right (hf.bounds t).1 (hg.bounds t).2

lemma Density.earlier (hg : Density v g) (hx : x ∈ Icc (0:ℝ) 1)
    (h : v ≤ y-x) : overlap (strip y x) g ≤ 1/2 := by
  have hf := strip_density y hx
  have hm : overlap (strip y x) g ≤ ∫ t, (1/2:ℝ)*g t := by
    apply integral_mono (hf.product g hg.integrable) (hg.integrable.const_mul _)
    intro t
    change strip y x t * g t ≤ _ * _
    rcases le_or_gt t v with ht|ht
    · exact mul_le_mul_of_nonneg_right (strip_half (ht.trans h)) (hg.bounds t).1
    rw [hg.late ht,mul_zero,mul_zero]
  rw [integral_const_mul] at hm
  linarith [hg.area]

lemma Density.disjoint (hg : Density v g) (hx : x ≤ 1)
    (h : v ≤ y+x-2) : overlap (strip y x) g = 0 := by
  have e : (fun t => strip y x t * g t) = fun _ => 0 := by
    funext t
    rcases le_or_gt t v with ht|ht
    · rw [strip_early hx (ht.trans h),zero_mul]
    rw [hg.late ht,mul_zero]
  unfold overlap
  rw [e,integral_zero]

end
end MultiplicationBudget.ReverseBounds
