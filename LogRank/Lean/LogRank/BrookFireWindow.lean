module

public import LogRank.BrookFire

/-! Further restrictions on the output side preserve the bound on the reversed tensor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
namespace Fire

variable {I : Type} [Fintype I] {d h n : ℕ}

variable {s : ℝ}

def window (s : ℝ) (g a : I → ℝ) :=
  above ((s^16)^2) g (below (s^2) g a)

theorem window_split (A : BranchMap I h) (k : ℕ) (hs : 1 ≤ s)
    (g b τ a c : I → ℝ) :
    branch A τ (below (s^2) g a) c =
      branch A τ (window s g a) (light k b c) +
      branch A τ (window s g a) (heavy k b c) +
      branch A τ (below ((s^16)^2) g a) c := by
  have hp : 0 < s := zero_lt_one.trans_le hs
  have hm : s ≤ s^16 := by
    simpa only [pow_one] using pow_le_pow_right₀ hs (by decide : 1 ≤ 16)
  have hu : 1 / (1024*(s^16)^2) ≤ 1 / (1024*s^2) := by
    refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hm _) (by norm_num)
  ext o p
  rcases p with ⟨i,x⟩
  simp only [Matrix.add_apply,branch_apply,window,above,below,heavy,light]
  by_cases h : g o < 1 / (1024*(s^16)^2)
  · simp only [ite_eq_left h,ite_eq_left (h.trans_le hu),zero_mul,zero_add]
  simp only [ite_eq_right h]
  split_ifs <;> simp

theorem window_turn {A : BranchMap I h} {a c g : I → ℝ} {C : ℝ}
    (ht : Cost (Exchange.turn (screened A (below (s^2) g a) c)) C)
    (hc : 0 ≤ C) :
    Cost (Exchange.turn (screened A (window s g a) c)) C := by
  let w (p : Tape I h × I) : ℝ := if g p.2 < 1/(1024*(s^16)^2) then 0 else 1
  have hw : Cost (diagonal w) 1 :=
    diag_cost (fun i => by unfold w; split <;> norm_num)
  have he : Exchange.turn (screened A (window s g a) c) =
      Exchange.turn (screened A (below (s^2) g a) c) * diagonal w := by
    ext i p
    rw [Matrix.mul_diagonal]
    simp only [Exchange.turn,Matrix.of_apply,screened_apply,window,above,w]
    split <;> simp
  rw [he]
  simpa only [mul_one] using ht.comp hw hc

end Fire
end LogRank.Square.Fast.Brook
