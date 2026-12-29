module

public import LogRank.SlotSmoothSpectral

/-! Summing the smoothed errors over a uniform experiment leaves
only the increase of the spectral potential. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotSmooth

open Finset Matrix Angle StatePick SlotEntropy PairLaw Real
open scoped Classical
variable {I X D : Type} [Fintype I] {M e : ℝ} {A B : Matrix I I ℝ}

theorem price (P : View A) (Q : View B) (hM : 4 ≤ log M) (hp : 0 < M) (he : 0 < e) :
    mass (P.rt - smooth P Q M * Q.rt) ≤
      A.trace/M + 4*(P.val - (A*Q.price (e/M)).trace + B.trace + Fintype.card I*e) / log M := by
  have hb := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ =>
    mul_le_mul_of_nonneg_left (scalar hM hp (P.nn i) (Q.nn j) he)
      (show 0 ≤ P.joint Q i j from sq_nonneg _)
  have ht : (A*Q.price (e/M)).trace =
      ∑ i, ∑ j, P.joint Q i j * (P.d i * StatePick.slope (e/M) (Q.d j)) := by
    conv => lhs; arg 1; arg 1; rw [P.eq]
    exact P.pair Q _ _
  have hx (a b c d : ℝ) : c * (a/M + 4*b/d) = c*a/M + 4*(c*b)/d := by ring
  simp only [hx,sum_add_distrib,← Finset.sum_div,← Finset.mul_sum] at hb
  rw [P.first Q P.d,P.sum_d] at hb
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at hb
  rw [P.first Q (fun i => P.d i * log (P.d i)),P.second Q Q.d,
    P.first Q (fun _ => e),sum_const,card_univ,nsmul_eq_mul,Q.sum_d,← ht] at hb
  rw [smooth_mass,mul_add,mul_add,mul_sub]
  exact hb

variable [Fintype X] [Nonempty X] [Fintype D] [Nonempty D]
  {α : Matrix X I ℝ} {β : D → Matrix X I ℝ}

omit [Nonempty D] in
private theorem mean_div (g : D → ℝ) (c : ℝ) :
    mean (fun d => g d / c) = mean g / c := by
  simp only [div_eq_mul_inv,PairLaw.times']

theorem average (hM : 4 ≤ log M) (hp : 0 < M) (hu : ∀ d x, β d x ⬝ᵥ β d x = 1)
    (hm : ∀ i j, mean (fun d => density (β d) i j) = density α i j) :
    mean (fun d => mass ((spectrum (β d)).rt -
      smooth (spectrum (β d)) (spectrum α) M * (spectrum α).rt)) ≤
      1/M + 4*(mean (fun d => (spectrum (β d)).val) - (spectrum α).val) / log M := by
  let L := mean (fun d => mass ((spectrum (β d)).rt -
    smooth (spectrum (β d)) (spectrum α) M * (spectrum α).rt))
  let R := 1/M + 4*(mean (fun d => (spectrum (β d)).val) - (spectrum α).val) / log M
  have hl : 0 < log M := by linarith only [hM]
  have hb (e : ℝ) (he : 0 < e) : L ≤ R + (4*Fintype.card I / log M)*e := by
    have h := PairLaw.mono fun d => price (spectrum (β d)) (spectrum α) hM hp he
    simp only [density_trace (hu _),PairLaw.plus,mean_div,PairLaw.times,PairLaw.diff,
      mean_trace hm,(spectrum α).tangent,PairLaw.const] at h
    unfold L R
    exact h.trans_eq (by ring)
  change L ≤ R
  by_contra! hh
  let w := 4*Fintype.card I / log M
  have hw : 0 ≤ w := by unfold w; positivity
  let e := (L-R)/(w+1)
  have he : 0 < e := div_pos (sub_pos.mpr hh) (by positivity)
  have ht : (w+1)*e = L-R := mul_div_cancel₀ _ (by positivity)
  have h : L ≤ R + w*e := hb e he
  linarith only [ht,h,he]

end LogRank.SlotSmooth
