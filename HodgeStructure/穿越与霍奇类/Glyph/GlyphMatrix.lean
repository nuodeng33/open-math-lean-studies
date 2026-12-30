import GlyphLift
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Pi

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Type*} [Fintype J]
def rows (v : I → J → ℚ) := (univ : Finset J).toList.map (fun j i => v i j)

omit [Fintype I] in
theorem rowMem (v : I → J → ℚ) (a : I → ℚ) :
    a ∈ rows v ↔ ∃ j, (fun i => v i j) = a := by simp [rows]

omit [Fintype J] in
theorem supportSum (s : Set I) [Fintype s] (g : I → ℚ)
    (h : ∀ i ∉ s, g i = 0) : ∑ i, g i = ∑ i : s, g i := by
  classical
  rw [← sum_subtype s.toFinset (by simp) g]
  exact (sum_subset (subset_univ _) (fun i _ hs => h i (by simpa using hs))).symm

theorem matrixDep (v : I → J → ℚ) (s : Set I) :
    qDep (rows v) s ↔ ¬ LinearIndependent ℚ (fun i : s => v i) := by
  classical
  rw [Fintype.not_linearIndependent_iff]
  constructor
  · rintro ⟨t,hn,hs,hv⟩
    refine ⟨fun i => t i,?_,?_⟩
    · funext j
      have h := hv (fun i => v i j) ((rowMem _ _).mpr ⟨j,rfl⟩)
      unfold qdot at h
      rw [supportSum s _ (fun i hi => by simp only [hs i hi,mul_zero])] at h
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply]
      change _ = (0:ℚ)
      rw [←h]
      exact sum_congr rfl fun i _ => mul_comm _ _
    · by_contra! h
      apply hn
      funext i
      by_cases hi : i ∈ s
      · exact h ⟨i,hi⟩
      · exact hs i hi
  · rintro ⟨g,h,i,hi⟩
    let t (j : I) := if h : j ∈ s then g ⟨j,h⟩ else 0
    refine ⟨t,?_,?_,?_⟩
    · intro he
      apply hi
      simpa [t,i.property] using congrFun he i.val
    · intro j hj
      simp [t,hj]
    · intro a ha
      obtain ⟨j,rfl⟩ := (rowMem _ _).mp ha
      have h0 := congrFun h j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at h0
      unfold qdot
      rw [supportSum s _ (fun k hk => by simp [t,hk])]
      change _ = (0:ℚ) at h0
      rw [← h0]
      apply sum_congr rfl
      intro k _
      simp [t,mul_comm]

end
end FiniteHodge
