module

public import LogRank.ShellKrawBase

/-! Count the coordinate flips that arrive in a prescribed layer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Fork Halo

variable {n : ℕ}

private theorem up (x : Fin n → ZMod 2) (j : Fin n) (hj : x j = 0) :
    cubeWeight (x + Pi.single j 1) = cubeWeight x + 1 := by
  have he : (univ.filter fun i => (x + Pi.single j 1 : Fin n → ZMod 2) i ≠ 0) =
      insert j (univ.filter fun i => x i ≠ 0) := by
    ext i
    by_cases h : i = j
    · simp [h,hj]
    simp [h]
  unfold cubeWeight
  rw [he,card_insert_of_notMem (by simp [hj])]

private theorem down (x : Fin n → ZMod 2) (j : Fin n) (hj : x j ≠ 0) :
    cubeWeight (x + Pi.single j 1) + 1 = cubeWeight x := by
  let e : Fin n → ZMod 2 := Pi.single j 1
  have he : (x + e) j = 0 := by
    rw [Pi.add_apply,show e j = 1 by simp [e]]
    exact (by decide : ∀ b : ZMod 2, b ≠ 0 → b + 1 = 0) _ hj
  have hh := (up (x + e) j he).symm
  change cubeWeight (x + e) + 1 = cubeWeight (x + e + e) at hh
  rwa [add_assoc,walsh_binary n e,add_zero] at hh

theorem count_flips (x : Fin n → ZMod 2) (d : ℕ) (a : ℝ) :
    (∑ j : Fin n, if cubeWeight (x + Pi.single j 1) = d then a else 0) =
      ((n:ℝ) - cubeWeight x) * (if cubeWeight x + 1 = d then a else 0) +
      ((d:ℝ) + 1) * (if cubeWeight x = d + 1 then a else 0) := by
  have hc : (univ.filter fun j => x j = 0).card + cubeWeight x = n :=
    (card_filter_add_card_filter_not (fun j => x j = 0)).trans
      (by rw [card_univ,Fintype.card_fin])
  rw [← sum_filter_add_sum_filter_not _ (fun j => x j = 0)]
  congr 1
  · calc
      _ = ∑ _j ∈ univ.filter (fun j => x j = 0),
            if cubeWeight x + 1 = d then a else 0 := by
        apply sum_congr rfl
        intro j hj
        rw [up x j (mem_filter.mp hj).2]
      _ = _ := by
        rw [sum_const,nsmul_eq_mul]
        congr 1
        exact (sub_eq_iff_eq_add.mpr (by exact_mod_cast hc.symm)).symm
  calc
    _ = ∑ _j ∈ univ.filter (fun j => x j ≠ 0),
          if cubeWeight x = d + 1 then a else 0 := by
      apply sum_congr rfl
      intro j hj
      have he := down x j (mem_filter.mp hj).2
      split_ifs <;> first | rfl | omega
    _ = _ := by
      rw [sum_const,nsmul_eq_mul]
      by_cases h : cubeWeight x = d+1
      · congr 1
        exact_mod_cast h
      rw [ite_eq_right h,mul_zero,mul_zero]

end LogRank.Shell
