module

public import LogRank.SlotFidelityPowers
public import LogRank.SlotFidelityTensor

/-! A lower bound for the nuclear norm of a rectangular product in terms of its
two Gram matrices. The factors may have different row types, or be singular. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotFidelity

open Matrix Angle
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

theorem root_pair (U : Matrix X I ℝ) (V : Matrix Y I ℝ)
    {P Q : Matrix I I ℝ} (hp : P.PosSemidef) (hq : Q.PosSemidef)
    (he : P * P = Uᵀ * U) (hf : Q * Q = Vᵀ * V) :
    (P * Q).trace ≤ nuclear (U * Vᵀ) := by
  obtain ⟨L,hl,hL⟩ := SlotMove.factor U hp he
  obtain ⟨R,hr,hR⟩ := SlotMove.factor V hq hf
  have h := trace_compress (U * Vᵀ) (L := L) (R := Rᵀ) hl (SwapDual.flip hr)
  rw [← Matrix.mul_assoc, hL, Matrix.mul_assoc, ← transpose_mul, hR, sym hq] at h
  exact h

theorem fidelity_mass (U : Matrix X I ℝ) (V : Matrix Y I ℝ) :
    (mass U + mass V - nuclear (Uᵀ * U - Vᵀ * V)) / 2 ≤ nuclear (U * Vᵀ) := by
  classical
  have hu : (Uᵀ * U).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self U
  have hv : (Vᵀ * V).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self V
  obtain ⟨P,hp,he⟩ := root_exists hu
  obtain ⟨Q,hq,hf⟩ := root_exists hv
  have h := powers_stormer hp hq
  rw [mass, transpose_sub, sym hp, sym hq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    trace_sub, trace_sub, trace_sub, he, hf, trace_mul_comm Q P, trace_mul_comm Uᵀ U,
    trace_mul_comm Vᵀ V, ← mass, ← mass] at h
  linarith only [h, root_pair U V hp hq he hf]

theorem fidelity (U : Matrix X I ℝ) (V : Matrix Y I ℝ)
    (hu : mass U = 1) (hv : mass V = 1) :
    1 - nuclear (Uᵀ * U - Vᵀ * V) / 2 ≤ nuclear (U * Vᵀ) := by
  have h := fidelity_mass U V
  rw [hu, hv] at h
  linarith only [h]

end LogRank.SlotFidelity
