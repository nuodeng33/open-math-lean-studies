module

public import LogRank.BrookBandIndex

/-! Local inverse costs for the output and residual costs for the distinguished input. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {v : Coef Z d}

open Sobolev
variable {j N : ℕ}

theorem center_G (hv : central v) (hj : j ≤ N) :
    center Z d * Arc.G v N j = Arc.G v N j := by
  obtain ⟨C,hC,_⟩ := Arc.G_origin v hj
  rw [← hC,← Matrix.mul_assoc,center_kernel hv]

theorem G_center (hv : central v) (hj : j ≤ N) :
    Arc.G v N j * center Z d = Arc.G v N j := by
  have he := congrArg Matrix.transpose (center_G hv hj)
  rwa [transpose_mul,center_symm,Arc.G_symm] at he

theorem letter_prefix (hv : central v) (hj : j ≤ N) :
    letter (Q v) * prefixBand (band v N) j = Arc.stem Z d * Arc.G v N j * Q v := by
  rw [letter,Matrix.mul_assoc _ (Q v),Q_prefix,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (center Z d),center_G hv hj]

theorem letter_probe (hv : central v) (hj : j ≤ N) :
    Probe v (4^d * amp j) (letter (Q v) * prefixBand (band v N) j) := by
  rw [letter_prefix hv hj]
  have ht := Arc.G_probe v hj
  refine ⟨projected_short ht.short (Q_short v),?_⟩
  obtain ⟨C,hC,hc⟩ := ht.factor
  refine ⟨C * Q v,?_,?_⟩
  · rw [← Matrix.mul_assoc,hC]
  simpa only [mul_one] using hc.comp (cost_one (Q_short v)) (sq_nonneg _)

theorem exact_output (v : Coef Z d) (hj : j ≤ N) :
    ∃ C : Op Z d, Q v * exactBand (band v N) j = kernel v * C ∧ Cost C ((amp j)^2) := by
  obtain ⟨C,hC,hc⟩ := Arc.G_origin v hj
  refine ⟨C * (Arc.J v N j * Q v),?_,?_⟩
  · rw [Q_exact,← Matrix.mul_assoc,hC,← Matrix.mul_assoc,Arc.G_J v N le_rfl]
  simpa only [mul_one] using hc.comp
    (cost_one (projected_short (Arc.J_short v N j) (Q_short v))) (sq_nonneg _)

theorem exact_input (v : Coef Z d) (N j : ℕ) :
    Cost ((Q v * exactBand (band v N) (j+1))ᵀ * kernel v) (reg j) := by
  have he : (Q v * exactBand (band v N) (j+1))ᵀ * kernel v =
      (Q v)ᵀ * (Arc.J v N (j+1) * (kernel v - Arc.G v N j * kernel v)) := by
    rw [Q_exact,transpose_mul,Arc.J_symm,Matrix.mul_assoc,Matrix.mul_sub,
      ← Matrix.mul_assoc (Arc.J v N (j+1)) (Arc.G v N j),
      Arc.J_G_zero v N (Nat.lt_succ_self j),Matrix.zero_mul,sub_zero]
  rw [he]
  have h := (cost_one (Q_short v).trans).comp
    ((cost_one (Arc.J_short v N (j+1))).comp (Arc.G_res v N j) zero_le_one) zero_le_one
  simpa only [one_mul] using h

theorem amp_pow (j : ℕ) : amp j = (16:ℝ)^j := by
  rw [amp,wt,← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

end LogRank.Square.Fast.Brook
