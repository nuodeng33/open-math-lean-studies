import SplitDiagonal

namespace SignedBlocks
open Matrix Finset
noncomputable section
variable {K I V : Type*} [Field K] [Fintype I] [DecidableEq I]
variable {J : Submodule K (Matrix I I K)}
variable {X Y Z : Matrix I I K}

def duo (i j : I) : Matrix I I K := single i j 1 + single j i 1

def linked (J : Submodule K (Matrix I I K)) (i j : I) :=
  ∃ X ∈ J, X.transpose = X ∧ X i j ≠ 0

omit [Fintype I] in
theorem loopD {i : I} (h : single i i 1 ∈ J) : duo i i ∈ J := J.add_mem h h

theorem select (hj : jordan J) (hd : ∀ i, single i i 1 ∈ J)
    {i j : I} (h : linked J i j) : duo i j ∈ J := by
  by_cases he : i = j
  · subst j
    exact loopD (hd _)
  obtain ⟨X,hx,hs,hn⟩ := h
  have ha := hj _ (hd i) _ (hj _ hx _ (hd j))
  have heq : X j i = X i j := by
    simpa using congrArg (fun A : Matrix I I K => A i j) hs
  rw [Matrix.mul_add,Matrix.add_mul,←Matrix.mul_assoc,←Matrix.mul_assoc,
      Matrix.mul_assoc X, single_mul_single_of_ne _ _ _ _ he,
      single_mul_single_of_ne _ _ _ _ (Ne.symm he), Matrix.zero_mul, Matrix.mul_zero,
      add_zero,zero_add,single_mul_mul_single,single_mul_mul_single,heq] at ha
  apply (J.smul_mem_iff hn).mp
  simpa [duo,smul_add,Matrix.smul_single] using ha

theorem linkMul {i j k : I} (a : i ≠ j) (b : j ≠ k) (c : i ≠ k) :
    duo i j * duo j k = (single i k 1 : Matrix I I K) := by
  simp only [duo,Matrix.add_mul,Matrix.mul_add,single_mul_single_same,
    single_mul_single_of_ne _ _ _ _ a,single_mul_single_of_ne _ _ _ _ b,
    single_mul_single_of_ne _ _ _ _ c,one_mul,add_zero]

theorem follow (hj : jordan J) (hd : ∀ i, single i i 1 ∈ J)
    {i j k : I} (a : duo i j ∈ J) (b : duo j k ∈ J) : duo i k ∈ J := by
  by_cases hab : i=j
  · rwa [hab]
  by_cases hbc : j=k
  · rwa [←hbc]
  by_cases hac : i=k
  · rw [hac]
    exact loopD (hd _)
  have h := hj _ a _ b
  have he : duo j k * duo i j = (single k i 1 : Matrix I I K) := by
    rw [show duo j k = (duo k j : Matrix I I K) from add_comm _ _,
        show duo i j = (duo j i : Matrix I I K) from add_comm _ _]
    exact linkMul (Ne.symm hbc) (Ne.symm hab) (Ne.symm hac)
  rw [linkMul hab hbc hac,he] at h
  exact h

theorem reach (hj : jordan J) (hd : ∀ i, single i i 1 ∈ J)
    {i j : I} (hp : Relation.ReflTransGen (linked J) i j) : duo i j ∈ J := by
  induction hp with
  | refl => exact loopD (hd _)
  | tail _ h ih => exact follow hj hd ih (select hj hd h)

end
end SignedBlocks
