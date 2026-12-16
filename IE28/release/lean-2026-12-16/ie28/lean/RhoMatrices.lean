import RhoArithmetic
import KrylovMark

/-! Exact coefficient representations of the actual coalescent B−ρI and
g(J)(1+J), and checked left/right matrix-vector transport. -/
open Matrix
open scoped BigOperators

namespace IE28.Rho

def tail (g : Fin 11 → C) (i : Fin 11) (j : ℕ) : C :=
  if j ≤ i.val then g ⟨i.val-j,(Nat.sub_le _ _).trans_lt i.isLt⟩ else 0

def matA (g : Fin 11 → C) (i j : Fin 11) : C :=
  sub (add (smul ((j.val : ℚ)+1) (tail g i j.val))
    (smul (j.val : ℚ) (tail g i (j.val-1)))) (if i=j then X else 0)

def matD (g : Fin 11 → C) (i j : Fin 11) : C :=
  add (tail g i j.val) (tail g i (j.val+1))

def rightStep (A : Matrix (Fin 11) (Fin 11) C) (v : Fin 11 → C) : Fin 11 → C :=
  fun i => ∑ j, mul (A i j) (v j)

def leftStep (A : Matrix (Fin 11) (Fin 11) C) (w : Fin 11 → C) : Fin 11 → C :=
  fun j => ∑ i, mul (w i) (A i j)

def pair (v w : Fin 11 → C) : C :=
  ∑ i, mul (v i) (w i)

noncomputable section

theorem tail_transport (ρ : ℝ) (g : Fin 11 → C) (i j : Fin 11) :
    eval ρ (tail g i j.val) =
      companionPolynomial 0 (fun l => eval ρ (g l)) i j := by
  rw [companion_toeplitz,tail,toeplitzCoeff]
  split <;> simp [*,eval_zero]

theorem tail_transport_succ (ρ : ℝ) (g : Fin 11 → C) (i j : Fin 11) :
    eval ρ (tail g i (j.val+1)) =
      if h : j.val+1 < 11 then companionPolynomial 0 (fun l => eval ρ (g l)) i ⟨j.val+1,h⟩ else 0 := by
  split_ifs with h
  · exact tail_transport ρ g i ⟨j.val+1,h⟩
  · have hh : ¬ j.val+1 ≤ i.val := by have := i.isLt; omega
    rw [tail,if_neg hh,eval_zero]

theorem shiftedEuler_entry (i j : Fin 11) :
    (shiftedEuler : Matrix (Fin 11) (Fin 11) ℝ) i j =
      (if i=j then (j.val : ℝ)+1 else 0) + if i=predIndex j then (j.val : ℝ) else 0 := by
  by_cases h : j.val = 0
  · simp [shiftedEuler,weightedShift,Matrix.one_apply,h]
  · have h₁ : i.val = j.val-1+1 ↔ i = j := by rw [Nat.sub_add_cancel (by omega),Fin.ext_iff]
    have h₂ : i.val = j.val-1 ↔ i = predIndex j := by
      constructor <;> intro he
      · exact Fin.ext he
      · exact congrArg Fin.val he
    simp only [shiftedEuler,Matrix.add_apply,weightedShift,Nat.add_zero,h₁,h₂,Nat.descFactorial_one]
    by_cases hi : i = j <;> simp [Matrix.one_apply,hi] <;> ring

open private IE28.col_mul_single from ConfluentHessenberg in
theorem matA_transport (ρ : ℝ) (g : Fin 11 → C) (i j : Fin 11) :
    eval ρ (matA g i j) =
      (shiftedCollision (fun l => eval ρ (g l)) - ρ • (1 : Matrix (Fin 11) (Fin 11) ℝ)) i j := by
  rw [matA,eval_sub,eval_add,eval_smul,eval_smul,tail_transport,
    show j.val-1 = (predIndex j).val from rfl,tail_transport]
  simp only [shiftedCollision,Matrix.sub_apply,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,shiftedEuler_entry,
    mul_add,Finset.sum_add_distrib,IE28.col_mul_single,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
  by_cases h : i=j <;> simp [h,Matrix.one_apply,eval_X,eval_zero,mul_comm] <;> ring

open private IE28.col_mul_single from ConfluentHessenberg in
theorem matD_transport (ρ : ℝ) (g : Fin 11 → C) (i j : Fin 11) :
    eval ρ (matD g i j) =
      (companionPolynomial 0 (fun l => eval ρ (g l)) *
        (1+nodeCompanion (0 : Fin 11 → ℝ))) i j := by
  rw [matD,eval_add,tail_transport,tail_transport_succ,Matrix.mul_add,Matrix.mul_one,Matrix.add_apply]
  congr 1
  simp only [Matrix.mul_apply,nodeCompanion_zero]
  by_cases h : j.val+1 < 11
  · rw [dif_pos h]
    let k : Fin 11 := ⟨j.val+1,h⟩
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · simp [k]
    · intro l _ hl
      have hh : l.val ≠ j.val+1 := fun H => hl (Fin.ext H)
      rw [if_neg hh,mul_zero]
  · rw [dif_neg h]
    symm
    apply Finset.sum_eq_zero
    intro l _
    have hh : l.val ≠ j.val+1 := fun H => h (H ▸ l.isLt)
    rw [if_neg hh,mul_zero]

theorem rightStep_transport (ρ : ℝ) (hρ : ρ^11 = (Nat.factorial 11 : ℝ))
    (A : Matrix (Fin 11) (Fin 11) C) (v : Fin 11 → C) (i : Fin 11) :
    eval ρ (rightStep A v i) =
      (A.map (eval ρ) *ᵥ (fun j => eval ρ (v j))) i := by
  simp [rightStep,eval_finset_sum,eval_mul ρ hρ,Matrix.mulVec,Matrix.map_apply,dotProduct]

theorem leftStep_transport (ρ : ℝ) (hρ : ρ^11 = (Nat.factorial 11 : ℝ))
    (A : Matrix (Fin 11) (Fin 11) C) (w : Fin 11 → C) (j : Fin 11) :
    eval ρ (leftStep A w j) =
      ((fun i => eval ρ (w i)) ᵥ* A.map (eval ρ)) j := by
  simp [leftStep,eval_finset_sum,eval_mul ρ hρ,Matrix.vecMul,Matrix.map_apply,dotProduct]

theorem pair_transport (ρ : ℝ) (hρ : ρ^11 = (Nat.factorial 11 : ℝ)) (u v : Fin 11 → C) :
    eval ρ (pair u v) = ∑ i, eval ρ (u i)*eval ρ (v i) := by
  simp [pair,eval_finset_sum,eval_mul ρ hρ]

#print axioms IE28.Rho.matA_transport
#print axioms IE28.Rho.rightStep_transport

end
end IE28.Rho
