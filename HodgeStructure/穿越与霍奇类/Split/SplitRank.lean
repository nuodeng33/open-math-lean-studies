import SplitUnits

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}

variable {B : Type*} {b : I → B}

def joins (J : Submodule K (Matrix I I K)) (b : I → B) :=
  ∀ i j, b i = b j → Relation.ReflTransGen (linked J) i j

theorem expand (X : Matrix I I K) :
    (∑ i, ∑ j, X i j • duo i j) = X + X.transpose := by
  simp only [duo, smul_add, sum_add_distrib]
  ext a b
  simp [Matrix.sum_apply, Matrix.single_apply,ite_and]

variable [CharZero K]
theorem full (h1 : 1 ∈ J) (hj : jordan J) (hs : separates J)
    (hc : joins J b) (hx : fits b X) : X ∈ J := by
  apply halve
  have he := expand X
  rw [hx.2] at he
  rw [← he]
  apply J.sum_mem
  intro i _
  apply J.sum_mem
  intro j _
  by_cases h : b i = b j
  · exact J.smul_mem _ (reach hj (isolate h1 hj hs) (hc i j h))
  rw [hx.1 i j h,zero_smul]
  exact J.zero_mem

omit [Fintype I] [CharZero K] [DecidableEq I] in
theorem oneLine (v : I → K) (r : B) (hv : ∀ i, b i ≠ r → v i = 0) :
    fits b (vecMulVec v v) := by
  constructor
  · intro i j h
    by_cases he : b i = r
    · rw [vecMulVec_apply,hv j (fun g => h (he.trans g.symm)),mul_zero]
    · rw [vecMulVec_apply,hv i he,zero_mul]
  · ext i j
    simp [vecMulVec_apply,mul_comm]

end
end SignedBlocks
