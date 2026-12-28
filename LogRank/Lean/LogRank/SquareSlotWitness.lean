module

public import LogRank.SquareSlotWindow

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {Z : Type} [Fintype Z] {d k N : ℕ} {v f : Key Z d → ℝ} {ε : ℝ}

theorem amp_mono : Monotone amp := by
  apply monotone_nat_of_le_succ
  intro i
  rw [amp_succ]
  linarith [amp_pos i]

theorem basePrice_sixteen (d : ℕ) : 16 ≤ basePrice d := by
  have h : 4 ≤ routeFee d := by
    have h₀ : (4:ℝ) ≤ 4*((d:ℝ)+1) := by linarith [Nat.cast_nonneg (α := ℝ) d]
    exact h₀.trans ((show 4*((d:ℝ)+1) ≤ (4*((d:ℝ)+1))^1 by simp).trans
      (pow_le_pow_right₀ (by linarith) (show 1 ≤ d+1 by omega)))
  have hf : 4 ≤ fee d := h.trans (route_fee _)
  unfold basePrice
  nlinarith

theorem window_witness (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : 2*k ≤ d)
    (he : 0 < ε) (hε : ε ≤ 1)
    (hbig : windowConstant d k * ε < |f ⬝ᵥ v|^4) :
    ∃ s j : ℕ, 1 ≤ s ∧ s ≤ k ∧ amp j * ε ≤ 16 ∧
       (ε*amp j)^2 < en (read (stage v j) (concat f f) (s+s)) := by
  obtain ⟨N,hN,hB⟩ := window_length he hε
  have hn : ¬Window f v k N ε := fun h =>
    hbig.not_ge (inversion_window hd hf hv hc hz hk hkd he hN h)
  unfold Window at hn
  push Not at hn
  obtain ⟨s,hs,hk,j,hj,h⟩ := hn
  have hb := (mul_le_mul_of_nonneg_right (amp_mono hj) he.le).trans hB
  refine ⟨s,j,hs,hk,hb,lt_of_le_of_lt ?_ h⟩
  rw [mul_comm ε,sq,mul_assoc (basePrice d)]
  exact mul_le_mul_of_nonneg_right (hb.trans (basePrice_sixteen _))
    (mul_nonneg (amp_pos _).le he.le)

/-- A violating probe can be chosen from a geometric list of scales.
Its read order is even and its preimage has controlled cost. -/
theorem bounded_probe (hd : 1 ≤ d) (hf : en f ≤ 1) (hv : en v ≤ 1)
    (hc : central v) (hz : f (empty Z d) = 0) (hk : DegreeLE f k) (hkd : 2*k ≤ d)
    (he : 0 < ε) (hε : ε ≤ 1)
    (hbig : windowConstant d k * ε < |f ⬝ᵥ v|^4) :
    ∃ (s j : ℕ) (B : Op Z d), 1 ≤ s ∧ s ≤ k ∧
      1 ≤ amp j ∧ amp j * ε ≤ 16 ∧
      hankel v * B = stage v j ∧ Moment.opLE B (amp j) ∧
      Moment.Contractive (hankel v * B) ∧
      (ε*amp j)^2 < en (read (hankel v * B) (concat f f) (s+s)) := by
  obtain ⟨s,j,hs,hsk,hb,hq⟩ := window_witness hd hf hv hc hz hk hkd he hε hbig
  have hp := stage_probe v j
  obtain ⟨B,hB,ho⟩ := hp.factor
  exact ⟨s,j,B,hs,hsk,amp_ge _,hb,hB,ho,hB.symm ▸ hp.short,hB.symm ▸ hq⟩

end LogRank.Square
