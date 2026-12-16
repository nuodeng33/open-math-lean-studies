import MAISO4Stationary

/-! # The stress equation is forced by unrestricted optimality
Coordinates are varied in the actual tied parameter W, not in an
independently variable Gram matrix. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



def stress (S : ℝ) (W : Net n m) (b : X m) : Net m m :=
  fun i j => ∫ x, residue W b i x * x j ∂inputLaw m S

def kick (W : Net n m) (r : Fin n) (k : Fin m) (t : ℝ) : Net n m :=
  fun a i => W a i + if a=r then (if i=k then t else 0) else 0

theorem kick_gram (W : Net n m) (r : Fin n) (k i j : Fin m) (t : ℝ) :
    ((kick W r k t).transpose * kick W r k t) i j =
      (W.transpose * W) i j + (if i=k then t * W r j else 0) +
      (if j=k then t * W r i else 0) + (if i=k then if j=k then t^2 else 0 else 0) := by
  have h (a : Fin n) :
      kick W r k t a i * kick W r k t a j =
        W a i * W a j +
          if a=r then ((if i=k then t * W r j else 0) + (if j=k then t * W r i else 0) +
            (if i=k then if j=k then t^2 else 0 else 0)) else 0 := by
    by_cases ha : a = r
    · subst a; unfold kick; split_ifs <;> ring
    · simp [kick,ha]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, h, Finset.sum_add_distrib]
  simp [add_assoc]

def slope (W : Net n m) (r : Fin n) (k i : Fin m) (x : X m) :=
  (if i=k then ∑ j, W r j * x j else 0) + W r i * x k

theorem kick_score (W : Net n m) (b : X m) (r : Fin n) (k i : Fin m) (x : X m) (t : ℝ) :
    score (kick W r k t) b i x = score W b i x + t*slope W r k i x +
      t^2*(if i=k then x k else 0) := by
  unfold score affineRow slope
  by_cases hi : i = k
  · subst i
    simp only [kick_gram,if_true,add_mul,ite_mul,zero_mul,Finset.sum_add_distrib]
    simp [mul_assoc, ← Finset.mul_sum]
    ring
  · simp [kick_gram,hi,add_mul,ite_mul,Finset.sum_add_distrib,mul_assoc,add_assoc]

theorem first_row (hS : 0 ≤ S) (hu : S ≤ 1) (W : Net n m) (b : X m)
    (r : Fin n) (k i : Fin m) :
    first S W b i (slope W r k i) =
      (if i=k then ∑ j, W r j * stress S W b i j else 0) + W r i * stress S W b i k := by
  have hl (j : Fin m) := (residue_times hS hu W b i (continuous_apply j)).const_mul (W r j)
  have he : ∀ x, residue W b i x * slope W r k i x =
      (if i=k then ∑ j, W r j * (residue W b i x * x j) else 0) +
        W r i * (residue W b i x * x k) := by
    intro x
    unfold slope
    split_ifs
    · rw [mul_add,Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun _ _ => by ring
      · ring
    · ring
  unfold first
  simp_rw [he]
  by_cases hi : i=k
  · subst k
    simp only [if_true]
    rw [integral_add (integrable_finset_sum Finset.univ fun j _ => hl j) (hl i),
      integral_finset_sum _ (fun j _ => hl j)]
    simp_rw [integral_const_mul]
    rfl
  · simp only [if_neg hi,zero_add,integral_const_mul]
    rfl

theorem matrix_stationary (hS : 0 ≤ S) (hu : S ≤ 1)
    {W : Net n m} {b : X m} (h : optimum S 1 W b) :
    W * (stress S W b + (stress S W b).transpose) = 0 := by
  ext r k
  have hstat : ∑ i, first S W b i (slope W r k i) = 0 := by
    refine stationary (e := fun i x => if i=k then x k else 0) hS hu h
      (fun i => ?_) (fun i => ?_) (fun t => ⟨kick W r k t,b,fun i x => kick_score W b r k i x t⟩)
    · unfold slope; split_ifs <;> fun_prop
    · dsimp; split_ifs <;> fun_prop
  simp only [first_row hS hu,Finset.sum_add_distrib] at hstat
  simp only [Matrix.mul_apply,Matrix.add_apply,Matrix.transpose_apply,Matrix.zero_apply,
    mul_add,Finset.sum_add_distrib]
  simpa [add_comm] using hstat

#print axioms matrix_stationary

end
end MAIS.O4.Rank
