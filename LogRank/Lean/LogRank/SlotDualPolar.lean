module

public import LogRank.SlotDualCore
public import LogRank.SwapDualLanes
public import Mathlib.Analysis.Matrix.Order

/-! Rectangular polar tests on the two orders of the common tensor coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.SlotDual
open Matrix Angle
open scoped Classical Kronecker

variable {X Y I J D : Type}

theorem kron_pos {U : Matrix X X ℝ} {V : Matrix Y Y ℝ}
    (hu : U.PosSemidef) (hv : V.PosSemidef) : (U ⊗ₖ V).PosSemidef :=
  hu.kronecker hv

variable [Fintype X] [Fintype Y] [Fintype I] [Fintype J] [Fintype D]

private theorem polar_relabel {U : Matrix I J ℝ} (h : PolarTest U)
    (e : X ≃ I) (f : Y ≃ J) : PolarTest (U.submatrix e f) := by
  intro Z _ A
  let C := A.submatrix id e.symm
  have hc : mass C = mass A := by
    rw [mass_sum,mass_sum]
    exact Finset.sum_congr rfl fun z _ => Equiv.sum_comp e.symm (fun x => A z x ^ 2)
  have he (z : Z) (y : Y) : (A * U.submatrix e f) z y = (C * U) z (f y) := by
    rw [Matrix.mul_apply,Matrix.mul_apply]
    exact Fintype.sum_equiv e _ _ fun x => by simp [C]
  refine le_trans (le_of_eq ?_) ((h C).trans_eq hc)
  rw [mass_sum,mass_sum]
  simp only [he]
  exact Finset.sum_congr rfl fun z _ => Equiv.sum_comp f (fun j => (C * U) z j ^ 2)

private theorem polar_kron {U : Matrix X I ℝ} {V : Matrix Y J ℝ}
    (hu : PolarTest U) (hv : PolarTest V) : PolarTest (U ⊗ₖ V) := by
  have hl : PolarTest (U ⊗ₖ (1 : Matrix Y Y ℝ)) := by
    have he : U ⊗ₖ (1 : Matrix Y Y ℝ) = SwapDual.repeatOn Y U := by
      ext ⟨x,y⟩ ⟨i,z⟩
      simp [SwapDual.repeatOn,Matrix.one_apply]
    rw [he]
    intro W _ A
    exact SwapDual.polar_repeat (J := Y) hu A
  have hr : PolarTest ((1 : Matrix I I ℝ) ⊗ₖ V) := by
    have he : (1 : Matrix I I ℝ) ⊗ₖ V =
        (SwapDual.repeatOn I V).submatrix (Equiv.prodComm I Y) (Equiv.prodComm I J) := by
      ext ⟨i,y⟩ ⟨k,j⟩
      simp [SwapDual.repeatOn,Matrix.one_apply]
    rw [he]
    intro W _ A
    exact polar_relabel (SwapDual.polar_repeat (J := I) hv)
      (Equiv.prodComm I Y) (Equiv.prodComm I J) A
  intro Z _ A
  have he : U ⊗ₖ V =
      (U ⊗ₖ (1 : Matrix Y Y ℝ)) * ((1 : Matrix I I ℝ) ⊗ₖ V) := by
    rw [← mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]
  rw [he,← Matrix.mul_assoc]
  exact (hr _).trans (hl _)

theorem combine {L : Matrix (D × I) X ℝ} {B : Matrix J Y ℝ}
    (hL : PolarTest Lᵀ) (hB : PolarTest Bᵀ) : PolarTest (L ⊗ₖ B)ᵀ :=
  polar_kron hL hB

theorem turn {H : Matrix I X ℝ} {N : Matrix (D × J) Y ℝ}
    (hH : PolarTest Hᵀ) (hN : PolarTest Nᵀ) : PolarTest (fast H N)ᵀ :=
  polar_relabel (combine hN hH) (Equiv.prodComm X Y) (SlotMix.perm D I J)

end LogRank.SlotDual
