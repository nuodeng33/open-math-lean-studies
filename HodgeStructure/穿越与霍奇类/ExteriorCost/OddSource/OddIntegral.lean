import OddDetect

namespace OddSource

theorem integerRows {ι ρ : Type*} [Fintype ι] [Fintype ρ] [DecidableEq ι]
    (A : Matrix ρ ι ℤ) (B : Matrix ι ρ ℤ) (h : B * A = 1) :
    Submodule.span ℤ (Set.range (fun i => A i)) = ⊤ := by
  let S := Submodule.span ℤ (Set.range (fun i => A i))
  have hb (i : ι) : Pi.single i (1 : ℤ) ∈ S := by
    have he : Pi.single i (1 : ℤ) = ∑ k, (B i k) • A k := by
      funext j
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [← Matrix.mul_apply, h, Matrix.one_apply, Pi.single_apply]
      grind
    rw [he]
    exact S.sum_mem fun k _ => S.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  apply Submodule.eq_top_iff'.mpr
  intro x
  have hexp : x = ∑ i, x i • Pi.single i (1 : ℤ) := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j]
    · rw [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · intro i hi
      rw [Pi.smul_apply, Pi.single_eq_of_ne hi.symm, smul_zero]
  rw [hexp]
  exact S.sum_mem fun i _ => S.smul_mem _ (hb i)

def fourRows : Matrix (Fin 4) (Fin 3) ℤ :=
  !![2, 0,-1;  2,-1, 0;  0, 2,-1; -1, 2, 0]

def recoverThree : Matrix (Fin 3) (Fin 4) ℤ :=
  !![1, 0,-1, 1;  2,-1,-2, 2;  1, 0,-2, 2]

def fiveRows : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 1, 0, 0, 0;
     1, 0, 0, 0, 2;
     0,-1, 2,-1, 0;
     0,-1, 1, 1,-1;
     0, 1, 1,-1, 0]

def recoverFive : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-8, 1,-4, 2, 6;
      1, 0, 0, 0, 0;
      2, 0, 1, 0,-1;
      3, 0, 1, 0,-2;
      4, 0, 2,-1,-3]

theorem inverseThree : recoverThree * fourRows = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
    recoverThree, fourRows]

theorem inverseFive : recoverFive * fiveRows = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_succ,
    recoverFive, fiveRows]

theorem fullThree : Submodule.span ℤ (Set.range (fun i => fourRows i)) = ⊤ :=
  integerRows fourRows recoverThree inverseThree

theorem fullFive : Submodule.span ℤ (Set.range (fun i => fiveRows i)) = ⊤ :=
  integerRows fiveRows recoverFive inverseFive

end OddSource
