import PressCore
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

def selfAdj (J : Submodule ℝ (Matrix I I ℝ)) : Prop :=
  ∀ A ∈ J, A.transpose = A

def least (J : Submodule ℝ (Matrix I I ℝ)) (A : Matrix I I ℝ) : Prop :=
  A ∈ J ∧ A ≠ 0 ∧ ∀ B ∈ J, (∀ y, A *ᵥ y = 0 → B *ᵥ y = 0) →
    ∀ z, A *ᵥ z ≠ 0 → B *ᵥ z = 0 → B = 0

theorem minimum (h : ∃ A ∈ J, A ≠ 0) : ∃ A, least J A := by
  classical
  let cost := fun C : Matrix I I ℝ =>
    Module.finrank ℝ (I → ℝ) - Module.finrank ℝ (LinearMap.ker C.mulVecLin)
  have h' : ∃ n : ℕ, ∃ A ∈ J, A ≠ 0 ∧ cost A = n := by
    obtain ⟨A,ha,hn⟩ := h
    exact ⟨_,A,ha,hn,rfl⟩
  obtain ⟨A,ha,h0,hmin⟩ := Nat.find_spec h'
  refine ⟨A,ha,h0,?_⟩
  intro B hb hk z hz hB
  by_contra hne
  have hle : Nat.find h' ≤ cost B :=
    Nat.find_min' h' ⟨B,hb,hne,rfl⟩
  have hlt : LinearMap.ker A.mulVecLin < LinearMap.ker B.mulVecLin := by
    refine lt_of_le_not_ge (fun x hx => hk x hx) ?_
    intro hge
    exact hz (hge (show z ∈ LinearMap.ker B.mulVecLin from hB))
  have hdim := Submodule.finrank_lt_finrank_of_lt hlt
  have hbound := (LinearMap.ker B.mulVecLin).finrank_le
  dsimp only [cost] at hmin hle
  omega

theorem eigen (hs : A.transpose = A) (hn : A ≠ 0) :
    ∃ c : ℝ, ∃ v : I → ℝ, c ≠ 0 ∧ v ≠ 0 ∧ A *ᵥ v = c • v := by
  classical
  have hA : A.IsHermitian := isHermitian_iff_isSymm.mpr hs
  have h := mt hA.eigenvalues_eq_zero_iff.mp hn
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨_,_,hi,?_,hA.mulVec_eigenvectorBasis i⟩
  intro h0
  apply hA.eigenvectorBasis.orthonormal.ne_zero i
  ext j
  exact congrFun h0 j

theorem minimize (hj : jordan J) (hs : selfAdj J) (ha : least J A) :
    ∃ c : ℝ, c ≠ 0 ∧ A*A = c • A := by
  obtain ⟨c,v,hc,hv,h⟩ := eigen (hs _ ha.1) ha.2.1
  have hsq : A*A ∈ J := halve (hj _ ha.1 _ ha.1)
  have hn : A *ᵥ v ≠ 0 := by rw [h]; exact smul_ne_zero hc hv
  refine ⟨c,hc,sub_eq_zero.mp (ha.2.2 _ (J.sub_mem hsq (J.smul_mem c ha.1)) ?_ v hn ?_)⟩
  · intro y hy
    rw [sub_mulVec,← mulVec_mulVec,smul_mulVec,hy,mulVec_zero,smul_zero,sub_zero]
  · rw [sub_mulVec,← mulVec_mulVec,smul_mulVec,h,mulVec_smul,h,sub_self]

end
end SignedBlocks
