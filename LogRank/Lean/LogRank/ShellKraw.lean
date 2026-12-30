module

public import LogRank.ShellKrawRecurrence
public import LogRank.ShellPolynomialBase

/-! The monic Krawtchouk recurrence gives the factorial times
the sum of all Walsh characters of the given weight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Fork Halo

variable {n d : ℕ}

theorem poly_layers (t : Fin n → ZMod 2) (d : ℕ) :
    poly n (R t) d = (d.factorial : ℝ) * layerSum t d := by
  induction d using Nat.twoStepInduction with
  | zero => simp [poly,layerSum_zero]
  | one => simp [poly,layerSum_one]
  | more d h₀ h₁ =>
    rw [poly.eq_3,h₀,h₁,mul_left_comm (R t),layerSum_step]
    simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    ring

theorem poly_walsh (t : Fin n → ZMod 2) (_hd : d ≤ n) :
    poly n (R t) d = (d.factorial : ℝ) *
      ∑ x ∈ univ.filter (fun x => cubeWeight x = d), walshChar x t :=
  poly_layers t d

end LogRank.Shell
