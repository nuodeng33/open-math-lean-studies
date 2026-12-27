module

public import LogRank.OrbitRank
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal

/-! Average with independent input bits of bias x towards false.
The univariate degree is bounded by the logarithm of orbit rank. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Orbit

open Finset Matrix Module
variable {n d k : ℕ}

open Polynomial

def weight : ℝ[X] := C (1/2:ℝ)*(1-X)

def curve : {n : ℕ} → (Cube n → ℝ) → ℝ[X]
  | 0,f => C (f Fin.elim0)
  | n+1,f => curve (n := n) (piece f false) + weight *
      (curve (piece f true) - curve (piece f false))

theorem curve_sub (f g : Cube n → ℝ) : curve (f-g) = curve f - curve g := by
  have hp {k : ℕ} (f g : Cube (k+1) → ℝ) (b : Bool) :
      piece (f-g) b = piece f b - piece g b := rfl
  induction n with
  | zero => simp [curve]
  | succ n ih =>
    simp only [curve,hp,ih]
    ring

theorem curve_zero (n : ℕ) : curve (0 : Cube n → ℝ) = 0 := by
  simpa using curve_sub (0 : Cube n → ℝ) 0

theorem weight_deg : weight.natDegree ≤ 1 := by
  apply (natDegree_C_mul_le _ _).trans
  exact (natDegree_sub_le 1 (X : ℝ[X])).trans (by simp)

theorem orbit_zero {f : Cube n → ℝ} (h : (orbit f).rank = 0) : f = 0 := by
  rw [← Matrix.finrank_span_range_row,Submodule.finrank_eq_zero] at h
  have hf : (orbit f).row (fun _ => id) ∈ Submodule.span ℝ (Set.range (orbit f).row) :=
    Submodule.subset_span (Set.mem_range_self _)
  rw [h] at hf
  exact (Submodule.mem_bot ℝ).mp hf

theorem curve_deg {f : Cube n → ℝ} (hr : (orbit f).rank < 2^(d+1)) :
    (curve f).natDegree ≤ d := by
  induction n generalizing d with
  | zero => simp [curve]
  | succ n ih =>
    rw [curve,← curve_sub]
    apply natDegree_add_le_of_degree_le (ih ((piece_rank f false).trans_lt hr))
    have he := (delta_rank f).trans_lt hr
    rw [pow_succ' 2 d] at he
    have hu : (orbit (delta f)).rank < 2^d := by omega
    change (weight * curve (delta f)).natDegree ≤ d
    cases d with
    | zero =>
      rw [orbit_zero (show (orbit (delta f)).rank = 0 by omega),curve_zero,mul_zero]
      simp
    | succ d =>
      apply natDegree_mul_le.trans
      have := ih hu
      have := weight_deg
      omega

end LogRank.Orbit
