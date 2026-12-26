module

public import RankCompetition.NR01.TransferScaleBilinear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Three pairs of test vectors with diagonal nonzero pairing
matrix recover a three-term sum of outer products exactly. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Matrix
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Scale

variable {d : ℕ}

abbrev Frame (d : ℕ) := Fin 3 → Profile d

def arrange (x : Frame d) := Matrix.of x

lemma compressed (M : Square d) (x y : Frame d) (l k : Fin 3) :
    (arrange x*M*(arrange y)ᵀ) l k = bilinear M (x l) (y k) := by
  rw [bilinear_apply]
  simp only [Matrix.mul_apply,arrange,Matrix.of_apply,Matrix.transpose_apply]

theorem reproduce {M : Square d} (U V x y : Frame d)
    (hM : M = (arrange U)ᵀ * arrange V)
    (ho : ∀ i j, i ≠ j → bilinear M (x i) (y j) = 0)
    (hp : ∀ i, 0 < bilinear M (x i) (y i)) (i j : Fin d) :
    M i j = ∑ l, (bilinear M (unitAt i) (y l) / bilinear M (x l) (y l)) *
      bilinear M (x l) (unitAt j) := by
  let A := (arrange U)ᵀ
  let B := arrange V
  let L := arrange x
  let R := (arrange y)ᵀ
  let D := diagonal (fun k => (bilinear M (x k) (y k))⁻¹)
  have h₁ : (L*A)*(B*R*D) = 1 := by
    have hh : L*M*R*D = 1 := by
      ext l k
      rw [Matrix.mul_diagonal]
      change (arrange x*M*(arrange y)ᵀ) l k * _ = _
      rw [compressed]
      by_cases he : l = k
      · subst l
        rw [mul_inv_cancel₀ (hp k).ne',Matrix.one_apply_eq]
      rw [ho _ _ he,zero_mul,Matrix.one_apply_ne he]
    change M = A*B at hM
    rw [hM] at hh
    simpa only [Matrix.mul_assoc] using hh
  have h₂ : (B*R*D)*(L*A) = 1 := (mul_eq_one_comm.mp h₁)
  have h₃ : M = M*R*D*(L*M) := by
    change M = A*B at hM
    calc
      _ = A*(1 : Square 3)*B := by rw [Matrix.mul_one,hM]
      _ = _ := by rw [← h₂,hM];simp only [Matrix.mul_assoc]
  have hh := congrArg (fun N : Square d => N i j) h₃
  change M i j = (M*R*D*(L*M)) i j at hh
  rw [Matrix.mul_apply] at hh
  rw [hh]
  apply Finset.sum_congr rfl
  intro l _
  rw [Matrix.mul_diagonal,div_eq_mul_inv,bilinear_unit_left,bilinear_unit_right]
  simp only [L,R,arrange,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply]

end RankCompetition.NR01.Transfer.Scale
