module

public import LogRank.EitherMenu

/-! Test a matrix against an isometry. No symmetry assumption
or spectral theorem is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paths

open Finset Matrix
variable {X Y I : Type} {n m k r d : ℕ}

variable [Fintype X] [Fintype Y] {U : X → Y → ℝ}

open scoped Classical in
def Iso (U : X → Y → ℝ) :=
  ∀ y z, ∑ x, U x y * U x z = if y = z then (1 : ℝ) else 0

theorem Iso.preserve (hu : Iso U) (v : Y → ℝ) :
    ∑ x, (∑ y, U x y * v y)^2 = ∑ y, (v y)^2 := by
  classical
  have he (x : X) : (∑ y, U x y * v y)^2 =
      ∑ y, ∑ z, U x y * U x z * (v y * v z) := by
    rw [sq,sum_mul]
    exact sum_congr rfl fun y _ => by
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  unfold Iso at hu
  simp only [← sum_mul,hu,ite_mul,one_mul,zero_mul]
  rw [Fintype.sum_ite_eq,sq]

theorem Iso.probe (hu : Iso U) (M : Matrix Y X ℝ) :
    (∑ x, ∑ y, U x y*M y x)^2 ≤ M.rank * ∑ x, ∑ y, M y x^2 := by
  have hh := Correlation.trace_bound (Matrix.of U * M)
  have ha (j : X) : ∑ i, ((Matrix.of U * M) i j)^2 = ∑ y, M y j^2 :=
    hu.preserve (fun y => M y j)
  simp only [ha] at hh
  apply hh.trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (rank_mul_le_right _ _))
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

def Mass (p : X → ℝ) := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

theorem Iso.scaled (hu : Iso U) {p : X → ℝ} {q : Y → ℝ} (hp : Mass p) (hq : Mass q)
    (S : Matrix X Y ℝ) (hs : ∀ x y, S x y ^2 ≤ 1) :
    (∑ x, ∑ y, U x y * S x y * (Real.sqrt (p x) * Real.sqrt (q y)))^2 ≤ S.rank := by
  classical
  let M := diagonal (fun y => Real.sqrt (q y)) * Sᵀ * diagonal (fun x => Real.sqrt (p x))
  have hr : M.rank ≤ S.rank := (rank_mul_le_left _ _).trans
    ((rank_mul_le_right _ _).trans_eq (rank_transpose _))
  have he (x y) : U x y * S x y * (Real.sqrt (p x) * Real.sqrt (q y)) = U x y * M y x := by
    unfold M
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,transpose_apply]
    ring
  have hm (x y) : M y x^2 ≤ p x*q y := by
    unfold M
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,transpose_apply,mul_pow,mul_pow,
      Real.sq_sqrt (hp.1 _),Real.sq_sqrt (hq.1 _)]
    have hx := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs x y) (hq.1 y)) (hp.1 x)
    simpa only [mul_one,mul_comm (q y) (p x)] using hx
  simp only [he]
  apply (hu.probe M).trans
  have ht : (∑ x, ∑ y, M y x^2) ≤ 1 := by
    apply (sum_le_sum fun x _ => sum_le_sum fun y _ => hm x y).trans
    simp only [← mul_sum,hq.2,mul_one,hp.2,le_refl]
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (by simpa using hr)

end LogRank.Paths
