import IsoSelect

/-! A weighted test reads the coefficient of any paired slot, including the even prime. -/
namespace Iso
open IsoMukai
variable {I R : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup R] [Module ℤ R]
  (B : R →ₗ[ℤ] R →ₗ[ℤ] ℤ) (s d : ℤ)

open scoped Classical
variable (t : I) (σ : Matching I)

theorem factor_when_fixed (ht : σ.val t = t) (x : I → L R) :
    starDiagram B s d t σ x =
    legs B σ x * (∏ i ∈ (gaps σ).erase t, divH s d (x i)) * divH 1 d (x t) := by
  unfold starDiagram
  have hg := mem_gaps.mpr ht.symm
  rw [← Finset.prod_erase_mul _ _ hg, ← mul_assoc]
  congr 1
  · congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      have hn : i ≠ t := fun h => (mem_edges.mp hi).ne (by rw [h, ht])
      have hm : σ.val i ≠ t := fun h => hn (σ.property.injective (h.trans ht.symm))
      simp only [ite_eq_right hn, ite_eq_right hm]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_right (Finset.mem_erase.mp hi).1]
  · rw [ite_eq_left rfl]

theorem gap_split :
    gaps (detach t σ) = insert t (insert (σ.val t) (gaps σ)) := by
  ext i
  by_cases h : i = t
  · simp [h]
  by_cases h' : i = σ.val t
  · simp [h']
  simp only [mem_gaps, Finset.mem_insert, detach_other t σ h h', h, h', false_or]

theorem edge_split (ht : σ.val t ≠ t) :
    edges σ = insert (min t (σ.val t)) (edges (detach t σ)) := by
  ext i
  by_cases h : i = t
  · rw [h, Finset.mem_insert, mem_edges, mem_edges, detach_fixed]
    rcases lt_or_gt_of_ne ht with hlt|hlt
    · simp [min_eq_right hlt.le, hlt.not_gt, hlt.ne']
    · simp [min_eq_left hlt.le, hlt]
  by_cases h' : i = σ.val t
  · rw [h', Finset.mem_insert, mem_edges, mem_edges, detach_mate, twice]
    rcases lt_or_gt_of_ne ht with hlt|hlt
    · simp [min_eq_right hlt.le, hlt]
    · simp [min_eq_left hlt.le, hlt.not_gt, hlt.ne']
  have ne : i ≠ min t (σ.val t) := by
    rcases min_choice t (σ.val t) with e|e
    · rwa [e]
    · rwa [e]
  simp only [Finset.mem_insert, ne, false_or, mem_edges, detach_other t σ h h']

theorem factor_when_paired (ht : σ.val t ≠ t) (x : I → L R) :
    starDiagram B s d t σ x =
    legs B (detach t σ) x * singles s d σ x * phi B s (x (σ.val t)) (x t) := by
  have hn : min t (σ.val t) ∉ edges (detach t σ) := by
    rcases min_choice t (σ.val t) with e|e <;> simp [e]
  unfold starDiagram
  rw [edge_split t σ ht, Finset.prod_insert hn, mul_assoc, mul_comm _ (_ * _)]
  congr 1
  · congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      have h₁ : i ≠ t := fun h => (mem_edges.mp hi).ne (by rw [h, detach_fixed])
      have h₂ : i ≠ σ.val t := fun h => (mem_edges.mp hi).ne (by rw [h, detach_mate])
      have h₃ : σ.val i ≠ t := fun h => h₂ (by rw [← h, twice])
      simp only [ite_eq_right h₁, ite_eq_right h₃, detach_other t σ h₁ h₂]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [ite_eq_right (show i ≠ t from fun h => ht (by subst i; exact (mem_gaps.mp hi).symm))]
  · rcases lt_or_gt_of_ne ht with hlt|hlt
    · simp [min_eq_right hlt.le, ht]
    · simp [min_eq_left hlt.le]

end Iso
