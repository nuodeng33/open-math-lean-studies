import ScopeTest

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {J : Submodule ℝ (Matrix I I ℝ)}
variable {A B C : Matrix I I ℝ}
variable {x y z : I → ℝ}

def covers (J : Submodule ℝ (Matrix I I ℝ)) : Prop :=
  ∀ X : Matrix I I ℝ, X.transpose = X → X ∈ J

theorem rayEval (x y : I → ℝ) : vecMulVec x x *ᵥ y = (x ⬝ᵥ y) • x := by
  rw [vecMulVec_mulVec]
  funext i
  exact mul_comm _ _

theorem coversTest (h : covers J) : tells J := by
  intro x y hx _ hxy
  have hs : (vecMulVec x x).transpose = vecMulVec x x := by
    ext i j
    simp [vecMulVec_apply,mul_comm]
  refine ⟨vecMulVec x x,h _ hs,?_⟩
  rw [rayEval,rayEval,hxy,zero_smul,dotProduct_zero,dotProduct_smul,smul_eq_mul]
  exact mul_ne_zero (sqpos hx).ne' (sqpos hx).ne'

variable [DecidableEq I]
omit [Fintype I] in
theorem matrixPair (i j : I) :
    brace (Pi.single i 1) (Pi.single j 1) = (duo i j : Matrix I I ℝ) := by
  have e (r s : I) : vecMulVec (Pi.single r 1) (Pi.single s 1) =
      (single r s 1 : Matrix I I ℝ) := by
    ext a b
    simp only [vecMulVec_apply,Pi.single_apply,single_apply,show (r=a) ↔ (a=r) from eq_comm,show (s=b) ↔ (b=s) from eq_comm]
    by_cases h : a=r <;> by_cases h' : b=s <;> simp [h,h']
  rw [brace,duo,e,e]

theorem complete (hj : jordan J) (hs : selfAdj J) (ht : tells J)
    (hj0 : ∃ A ∈ J, A ≠ 0) : covers J := by
  intro X hx
  have h := expand X
  rw [hx] at h
  apply halve
  rw [← h]
  apply J.sum_mem
  intro i _
  apply J.sum_mem
  intro j _
  rw [← matrixPair]
  exact J.smul_mem _ (independentRays hj hs ht hj0 _ _)

theorem criterion (hj : jordan J) (hs : selfAdj J) (h1 : 1 ∈ J) :
    covers J ↔ tells J := by
  refine ⟨coversTest,fun ht => ?_⟩
  cases isEmpty_or_nonempty I with
  | inl h =>
    intro X _
    rw [Subsingleton.elim X 0]
    exact J.zero_mem
  | inr h => exact complete hj hs ht ⟨1,h1,one_ne_zero⟩

end
end SignedBlocks
