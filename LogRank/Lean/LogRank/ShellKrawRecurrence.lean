module

public import LogRank.ShellKrawEdges

/-! Multiplication by the coordinate sum gives the two neighboring
Walsh layers with their exact multiplicities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Fork Halo

variable {n : ℕ}

def layerSum (t : Fin n → ZMod 2) (d : ℕ) : ℝ :=
  ∑ x ∈ univ.filter (fun x => cubeWeight x = d), walshChar x t

private theorem transfer (t : Fin n → ZMod 2) (d : ℕ) :
    R t * layerSum t d =
      ∑ x : Fin n → ZMod 2, ∑ j : Fin n,
        if cubeWeight (x + Pi.single j 1) = d then walshChar x t else 0 := by
  rw [R,sum_mul,sum_comm (s := (univ : Finset (Fin n → ZMod 2)))]
  apply sum_congr rfl
  intro j _
  let e : Fin n → ZMod 2 := Pi.single j 1
  rw [layerSum,sum_filter,Finset.mul_sum,← Equiv.sum_comp (Equiv.addRight e)
    (fun x => if cubeWeight (x + e) = d then walshChar x t else 0)]
  apply sum_congr rfl
  intro x _
  change walshChar e t * _ = if cubeWeight (x + e + e) = d then walshChar (x + e) t else 0
  rw [add_assoc,walsh_binary n e,add_zero,walshChar_mult,mul_ite,mul_zero,mul_comm]

theorem layerSum_zero (t : Fin n → ZMod 2) : layerSum t 0 = 1 := by
  have he : (univ.filter fun x : Fin n → ZMod 2 => cubeWeight x = 0) = {0} := by
    ext x
    simp [cubeWeight,filter_eq_empty_iff,funext_iff]
  rw [layerSum,he,sum_singleton]
  simp [walshChar]

theorem layerSum_one (t : Fin n → ZMod 2) : layerSum t 1 = R t := by
  have hh := transfer t 0
  rw [layerSum_zero,mul_one] at hh
  rw [hh,layerSum,sum_filter]
  apply sum_congr rfl
  intro x _
  simp [count_flips]

theorem layerSum_step (t : Fin n → ZMod 2) (d : ℕ) :
    R t * layerSum t (d+1) =
      ((n:ℝ) - d) * layerSum t d + ((d:ℝ) + 1 + 1) * layerSum t (d+2) := by
  rw [transfer,layerSum,layerSum,sum_filter,sum_filter,Finset.mul_sum,Finset.mul_sum,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [count_flips,Nat.cast_add,Nat.cast_one]
  by_cases h : cubeWeight x = d
  · simp [h,show d ≠ d+1+1 by omega]
  simp [h]

end LogRank.Shell
