module

public import LogRank.StatePickStability
public import LogRank.PairLawAverage

/-! A uniform mixture pays for the mean squared distance from the parent
square root. No lower bound on the positive spectrum is used. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotEntropy

open Finset Matrix Angle StatePick PairLaw
open scoped Classical

variable {X D I : Type} [Fintype X] [Fintype I] [Fintype D]

def density (α : Matrix X I ℝ) : Matrix I I ℝ :=
  (Fintype.card X : ℝ)⁻¹ • (αᵀ * α)

omit [Fintype I] in
theorem density_pos (α : Matrix X I ℝ) : (density α).PosSemidef :=
  (transpose_pos _).smul (by positivity)

def spectrum (α : Matrix X I ℝ) : View (density α) := see (density_pos α)

theorem root_pos (α : Matrix X I ℝ) : (spectrum α).rt.PosSemidef :=
  build_pos _ (fun _ => Real.sqrt_nonneg _)

omit [Fintype I] in
theorem density_entry (α : Matrix X I ℝ) (i j : I) :
    density α i j = mean (fun x => α x i * α x j) := by
  rw [density,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,as_sum,div_eq_mul_inv,mul_comm]
  rfl

theorem density_trace [Nonempty X] {α : Matrix X I ℝ} (hu : ∀ x, α x ⬝ᵥ α x = 1) :
    (density α).trace = 1 := by
  simp only [Matrix.trace,diag_apply,density_entry]
  rw [← PairLaw.sum_out]
  change mean (fun x => α x ⬝ᵥ α x) = 1
  simp only [hu,PairLaw.const]

theorem density_rank (α : Matrix X I ℝ) : (density α).rank ≤ α.rank := by
  rw [density,← Matrix.smul_mul]
  exact rank_mul_le_right _ _

variable [Nonempty D] {α : Matrix X I ℝ} {β : D → Matrix X I ℝ}

omit [Nonempty D] in
theorem mean_trace (hm : ∀ i j, mean (fun d => density (β d) i j) = density α i j)
    (N : Matrix I I ℝ) :
    mean (fun d => (density (β d)*N).trace) = (density α*N).trace := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,PairLaw.sum_out,PairLaw.times',hm]

theorem mixture (hm : ∀ i j, mean (fun d => density (β d) i j) = density α i j) :
    mean (fun d => mass ((spectrum (β d)).rt - (spectrum α).rt)) ≤
      mean (fun d => (spectrum (β d)).val) - (spectrum α).val := by
  let L := mean (fun d => mass ((spectrum (β d)).rt - (spectrum α).rt))
  let R := mean (fun d => (spectrum (β d)).val) - (spectrum α).val
  have hb (e : ℝ) (he : 0 < e) : L ≤ R + Fintype.card I * e := by
    have h := PairLaw.mono fun d => (spectrum (β d)).gap (spectrum α) he
    rw [PairLaw.plus,PairLaw.plus,PairLaw.diff,mean_trace hm,(spectrum α).tangent,
      PairLaw.const,PairLaw.const] at h
    unfold L R
    linarith only [h]
  change L ≤ R
  by_contra! hh
  let e := (L-R) / (Fintype.card I + 1 : ℝ)
  have he : 0 < e := div_pos (sub_pos.mpr hh) (by positivity)
  have ht : (Fintype.card I + 1 : ℝ)*e = L-R := mul_div_cancel₀ _ (by positivity)
  linarith only [ht,hb e he,he]

end LogRank.SlotEntropy
