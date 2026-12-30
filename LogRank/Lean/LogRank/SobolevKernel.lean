module

public import LogRank.SobolevMerge

/-! Filter the moment matrix in the weighted coordinates.
Every resulting physical probe is still a contraction with a known preimage. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Sobolev

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k h s N : ℕ}
    {f v : Coef Z d} {t η X b ξ ρ : ℝ} {G H P B : Op Z d}


def kernel (v : Coef Z d) := up Z d * hankel v * up Z d

def filterAt (v : Coef Z d) (j : ℕ) : Op Z d :=
  (shrink_exists (kernel v) (reg_pos j)).choose

def probeAt (v : Coef Z d) (j : ℕ) := down Z d * filterAt v j

theorem shrinks (v : Coef Z d) (j : ℕ) :
    Shrink (kernel v) (reg j) (filterAt v j) :=
  (shrink_exists (kernel v) (reg_pos j)).choose_spec

theorem transition (v : Coef Z d) (j : ℕ) :
    ∃ T, FilterStep (kernel v) (reg j) T ∧ filterAt v (j+1)*T = filterAt v j :=
  step_factor (shrinks v j) (shrinks v (j+1)) (reg_decr j)

theorem factors (v : Coef Z d) {j m : ℕ} (hjm : j ≤ m) :
    ∃ B : Op Z d, probeAt v m * B = probeAt v j ∧ Moment.Contractive B := by
  induction hjm with
  | refl =>
    refine ⟨1,Matrix.mul_one _,?_⟩
    intro x
    simp [Moment.test]
  | step h ih =>
    obtain ⟨B,hB,hb⟩ := ih
    obtain ⟨T,hT,he⟩ := transition v _
    refine ⟨T * B,?_,projected_short hT.short hb⟩
    rw [probeAt,← Matrix.mul_assoc _ T B,Matrix.mul_assoc _ _ T,he]
    exact hB

theorem origin (v : Coef Z d) (j : ℕ) :
    ∃ C, kernel v*C = filterAt v j ∧ Cost C ((amp j)^2) := by
  simpa only [reg,inv_inv] using shrink_factor (shrinks v j)

theorem physical {C : Op Z d} (he : kernel v*C = H) :
    hankel v * (up Z d*C) = down Z d * H := by
  rw [← he,kernel,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,right,Matrix.one_mul]

theorem genuine (v : Coef Z d) (j : ℕ) :
    Probe v (4^d*amp j) (probeAt v j) := by
  obtain ⟨C,hC,hc⟩ := origin v j
  refine ⟨projected_short down_short (shrinks v j).short,?_⟩
  refine ⟨up Z d*C,physical hC,?_⟩
  rw [mul_pow]
  exact up_cost.comp hc (by positivity)

end LogRank.Square.Fast.Sobolev
