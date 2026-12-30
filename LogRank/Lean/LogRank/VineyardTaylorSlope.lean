module

public import LogRank.VineyardTaylorEval
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Matrix Real Compression Square
open scoped Classical

variable {I J : Type} [Fintype I] {m n D : ℕ} {a : I → ℝ}

namespace Taylor

theorem form_one (G : Series I) (z : I → ℝ) :
    form (G 1) z = z ⬝ᵥ coeff₁ G := by
  rw [form_split,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  have h : Match.cons i (default : Tape I 0) = (fun _ : Fin 1 => i) := by
    funext j
    rw [show j = 0 by omega,Match.cons_zero]
  rw [form,Fintype.sum_unique,h]
  simp [coeff₁]

theorem form_scale (F : Tape I m → ℝ) (z : I → ℝ) (t : ℝ) :
    form F (t • z) = t^m * form F z := by
  simp only [form,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem slope (G : Series I) (hz : ∀ n, D < n → G n = 0) (z : I → ℝ) :
    HasDerivAt (fun t : ℝ => value D G (t • z)) (z ⬝ᵥ coeff₁ G) 0 := by
  have h (n : ℕ) : HasDerivAt (fun t : ℝ => form (G n) (t • z))
      (if n = 1 then z ⬝ᵥ coeff₁ G else 0) 0 := by
    simp only [form_scale]
    apply ((hasDerivAt_pow n (0:ℝ)).mul_const (form (G n) z)).congr_deriv
    rcases n with _|_|n
    · simp
    · simp [form_one]
    simp only [Nat.succ_sub_one,zero_pow (by omega : n+1 ≠ 0),mul_zero,zero_mul,
      ite_eq_right (by omega : n+2 ≠ 1)]
  have hd : HasDerivAt (fun t : ℝ => value D G (t • z))
      (∑ n ∈ range (D+1), if n = 1 then z ⬝ᵥ coeff₁ G else 0) 0 :=
    HasDerivAt.fun_sum (fun n _ => h n)
  apply hd.congr_deriv
  simp only [sum_ite_eq',mem_range]
  split
  · rfl
  · simp [coeff₁,hz 1 (by omega),dotProduct]

theorem shift_slope (D : ℕ) (F : Series I) (a z : I → ℝ) :
    HasDerivAt (fun t : ℝ => value D F (t • z - a)) (z ⬝ᵥ coeff₁ (shift D a F)) 0 := by
  simp only [shift_eval D F a]
  exact slope _ (shift_zero D a F) _

end Taylor

end LogRank.Vineyard
