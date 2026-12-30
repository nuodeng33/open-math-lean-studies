import KSFinalSlJoint

namespace KSFinal
namespace SupportLimit

open Finset

variable {I E : Type*} [AddCommGroup E] [Module ℚ E]

/-- A diagonal operator with known eigenvalues need only preserve
the given kernel, no algebraic representative is needed for it. -/
def Preserves (K : Submodule ℚ (I → E)) (a : I → ℚ) :=
  ∀ x ∈ K, (fun i => a i • x i) ∈ K

theorem zero_others {K : Submodule ℚ (I → E)} {a : I → ℚ}
    (p : Preserves K a) (q : Function.Injective a) (x : I → E) (h : x ∈ K)
    (i : I) (S : Finset I) :
    ∃ y ∈ K, y i = x i ∧ ∀ j ∈ S, j ≠ i → y j = 0 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨x,h,rfl,by simp⟩
  | @insert k S _ ih =>
    obtain ⟨y,m,e,t⟩ := ih
    by_cases eq : k = i
    · refine ⟨y,m,e,?_⟩
      intro j hj ne
      exact t j ((mem_insert.mp hj).resolve_left (by rwa [eq])) ne
    let z := fun j => (a k-a i)⁻¹ • ((a k - a j) • y j)
    have hz : z ∈ K := by
      have v := K.smul_mem (a k-a i)⁻¹ (K.sub_mem (K.smul_mem (a k) m) (p y m))
      simpa only [z,sub_smul,Pi.smul_def,Pi.sub_def] using v
    refine ⟨z,hz,?_,?_⟩
    · have f : a k - a i ≠ 0 := sub_ne_zero.mpr (q.ne eq)
      unfold z
      rw [inv_smul_smul₀ f,e]
    intro j hj ne
    rcases mem_insert.mp hj with rfl|hj
    · simp [z]
    simp [z,t j hj ne]

theorem axis [Fintype I] [DecidableEq I] {K : Submodule ℚ (I → E)} {a : I → ℚ}
    (p : Preserves K a) (q : Function.Injective a) {x : I → E} (h : x ∈ K)
    (i : I) : (fun j => if j=i then x i else 0) ∈ K := by
  obtain ⟨y,m,e,t⟩ := zero_others p q x h i univ
  have f : (fun j => if j=i then x i else 0) = y := by
    funext j
    split
    · rename_i v
      exact e.symm.trans (congrArg y v.symm)
    rename_i v
    exact (t j (mem_univ _) v).symm
  rwa [f]

end SupportLimit
end KSFinal
