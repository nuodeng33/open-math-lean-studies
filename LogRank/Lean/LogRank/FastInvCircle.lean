module

public import LogRank.SquareDeep
public import Mathlib.RingTheory.RootsOfUnity.Complex

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {N a b : ℕ} {ζ : ℂ}

theorem circle_aux (hζ : IsPrimitiveRoot ζ (N+1)) (ha : a ≤ N) (_hb : b ≤ N)
    (hab : b < a) : ∑ j : Fin (N+1), (ζ ^ j.val)^a * (conj (ζ ^ j.val))^b = 0 := by
  have hm (j : Fin (N+1)) :
      (ζ ^ j.val)^a * (conj (ζ ^ j.val))^b = (ζ^(a-b))^j.val := by
    have h : ζ^j.val * conj (ζ^j.val) = 1 := by
      rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,hζ.norm'_eq_one (by omega)]
      simp
    conv_lhs => rw [← Nat.sub_add_cancel hab.le,pow_add,mul_assoc,← mul_pow,h,one_pow,mul_one]
    rw [← pow_mul,Nat.mul_comm,pow_mul]
  simp only [hm]
  rw [Fin.sum_univ_eq_sum_range]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr
    (hζ.pow_ne_one_of_pos_of_lt (by omega : a-b ≠ 0) (by omega)))
  rw [geom_sum_mul,← pow_mul,Nat.mul_comm,pow_mul,hζ.pow_eq_one,one_pow,sub_self]

theorem circle (hζ : IsPrimitiveRoot ζ (N+1)) (ha : a ≤ N) (hb : b ≤ N) :
    ∑ j : Fin (N+1), (ζ ^ j.val)^a * (conj (ζ ^ j.val))^b =
      if a = b then ((N+1:ℕ):ℂ) else (0:ℂ) := by
  rcases lt_trichotomy b a with h|h|h
  · rw [ite_eq_right h.ne',circle_aux hζ ha hb h]
  · subst b
    have hh (j : Fin (N+1)) : (ζ ^ j.val)^a * (conj (ζ ^ j.val))^a = 1 := by
      rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,
        hζ.norm'_eq_one (by omega)]
      simp
    simp only [hh]
    simp
  rw [ite_eq_right h.ne]
  have hh := congrArg (starRingEnd ℂ) (circle_aux hζ hb ha h)
  simpa only [map_sum,map_mul,map_pow,starRingEnd_self_apply,map_zero,mul_comm] using hh

end LogRank.Square.Fast
