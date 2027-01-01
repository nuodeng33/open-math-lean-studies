import FixedGapBase

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [CharZero K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem pivot {A : Matrix ι ι K} (h : Aᵀ = -A) {i j : ι} (hij : A i j ≠ 0) :
    ∃ e : Fin 2 → ι, Function.Injective e ∧ e 0 = i ∧ e 1 = j := by
  have hn : i ≠ j := fun eq => hij (eq ▸ diagonal h i)
  refine ⟨![i,j],?_,rfl,rfl⟩
  intro a b he
  fin_cases a <;> fin_cases b <;> simp_all

theorem small_det {A : Matrix (Fin 2) (Fin 2) K} (h : Aᵀ = -A) :
    A.det = A 0 1 ^ 2 := by
  have e : A 1 0 = -A 0 1 := congrArg (fun M => M 0 1) h
  rw [Matrix.det_fin_two,diagonal h 0,e]
  ring

end FixedGap
