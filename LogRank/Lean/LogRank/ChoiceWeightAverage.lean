module

public import LogRank.ChoiceWeightCore

/-! The linear term of the spectral price averages to the trace of the
parent. No row needs to be a unit vector and the trace can vanish. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ChoiceWeight

open Finset Matrix Angle StatePick SlotEntropy PairLaw Real
open scoped Classical

variable {X D I : Type} {m k : ℕ} [Fintype I] [Fintype D] [Nonempty D]
    {M : ℝ}

theorem total_mean [Fintype X] (α : Matrix X I ℝ) :
    total α = mean (fun x => α x ⬝ᵥ α x) := by
  simp only [total,Matrix.trace,diag_apply,density_entry,← PairLaw.sum_out,dotProduct]

theorem total_nonneg [Fintype X] (α : Matrix X I ℝ) : 0 ≤ total α := by
  rw [total_mean]
  exact PairLaw.nn_of fun x => sum_nonneg fun _ _ => mul_self_nonneg _

theorem total_le [Fintype X] [Nonempty X] {α : Matrix X I ℝ}
    (hu : ∀ x, α x ⬝ᵥ α x ≤ 1) : total α ≤ 1 := by
  rw [total_mean]
  exact PairLaw.cap hu

omit [Nonempty D] in
theorem mean_total [Fintype X] {α : Matrix X I ℝ} {β : D → Matrix X I ℝ}
    (hm : ∀ i j, mean (fun d => density (β d) i j) = density α i j) :
    mean (fun d => total (β d)) = total α := by
  simp only [total,Matrix.trace,diag_apply,PairLaw.sum_out,hm]

omit [Nonempty D] in
private theorem mean_divide (g : D → ℝ) (c : ℝ) :
    mean (fun d => g d / c) = mean g / c := by
  simp only [div_eq_mul_inv,PairLaw.times']

theorem average [Fintype X] {α : Matrix X I ℝ} {β : D → Matrix X I ℝ}
    (hM : 4 ≤ log M) (hp : 0 < M)
    (hm : ∀ i j, mean (fun d => density (β d) i j) = density α i j) :
    SlotSmooth.error M α β ≤ total α/M +
      4*(mean (fun d => (spectrum (β d)).val) - (spectrum α).val) / log M := by
  let L := SlotSmooth.error M α β
  let R := total α/M + 4*(mean (fun d => (spectrum (β d)).val) - (spectrum α).val) / log M
  have hl : 0 < log M := by linarith only [hM]
  let w := 4 * Fintype.card I / log M
  have hw : 0 ≤ w := by unfold w; positivity
  have hb (e : ℝ) (he : 0 < e) : L ≤ R + w*e := by
    have h := PairLaw.mono fun d => SlotSmooth.price (spectrum (β d)) (spectrum α) hM hp he
    have htr : mean (fun d => (density (β d)).trace) = (density α).trace := mean_total hm
    simp only [PairLaw.plus,mean_divide,PairLaw.times,PairLaw.diff,mean_trace hm,
      (spectrum α).tangent,PairLaw.const,htr] at h
    unfold L R w total SlotSmooth.error
    exact h.trans_eq (by ring)
  change L ≤ R
  by_contra! hh
  let e := (L-R)/(w+1)
  have he : 0 < e := div_pos (sub_pos.mpr hh) (by positivity)
  have ht : (w+1)*e = L-R := mul_div_cancel₀ _ (by positivity)
  linarith only [ht,hb e he,he]

omit [Fintype I] in
theorem child_mean (α : Matrix (Fin m → D) I ℝ) (q : Fin m) (i j : I) :
    mean (fun d => density (child α q d) i j) = density α i j := by
  simp only [density_entry,child,submatrix_apply,id_eq]
  exact refresh q (fun v => α v i * α v j)

theorem child_total (α : Matrix (Fin m → D) I ℝ) (q : Fin m) :
    mean (fun d => total (child α q d)) = total α :=
  mean_total (child_mean α q)

end LogRank.ChoiceWeight
