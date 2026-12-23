module

public import StructureCompetition.BinaryForms.SmallTangent

/-! The asymptotic inactive-direction obstruction on the square root of d log d scale, with the sharp constant of the exterior estimate. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {b : ℝ}

theorem exterior_eventual (hb : 0<b) (hb' : b<1/π) :
    ∀ᶠ d : ℕ in atTop, ∀ l r : ℕ, 0<r → r≤2*l →
      (r<d → log d-1≤exteriorCap d r) →
      b≤l/Real.sqrt (d*log d) := by
  have hh : π*b<1 := by rw [mul_comm];exact (lt_div_iff₀ pi_pos).mp hb'
  have hk := pow_lt_one₀ (by positivity) hh (by decide : 2≠0)
  have hv : 1<1/(π*b)^2 := (one_lt_div (by positivity)).mpr hk
  obtain ⟨μ,hμ,hμ'⟩ := exists_between hv
  have hw := sub_pos.mpr ((lt_div_iff₀ (by positivity)).mp hμ')
  obtain ⟨δ,hδ,hu,ht⟩ := small_tangent hμ
  have hs : Tendsto (fun d : ℕ => Real.sqrt d) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun d : ℕ => log d) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,hs.eventually (eventually_gt_atTop (2*(π*b)^2/δ^2)),
    hl.eventually (eventually_gt_atTop (1/(1-μ*(π*b)^2)))] with d hd hs' hl'
  intro l r hr hk' he
  have hd' : 0<d := by omega
  have hp : 0<log d := Real.log_pos (by exact_mod_cast (show 1<d by omega))
  by_contra! hn
  have hy := angle_square hd' hk' ((div_lt_iff₀ (by positivity)).mp hn).le
  have hz := angle_small hd' hδ hy hs'
  have hm : r<d := by
    have hx := hz.trans_le hu
    rw [missingAngle,div_lt_div_iff₀ (by positivity) (by positivity)] at hx
    have hv' : π*r<π*d := by linarith only [hx]
    exact_mod_cast (mul_lt_mul_iff_right₀ pi_pos).mp hv'
  have hh' := angle_estimate hd' hr hy hμ (ht _ ⟨by unfold missingAngle;positivity,hz⟩)
  linarith only [he hm,hh',(div_lt_iff₀ hw).mp hl']

theorem balanced_log_loss {ι : Type*} {l : Filter ι} {D : ι → ℕ} {Q : ι → ℝ[X]}
    (hd : Tendsto D l atTop)
    (he : ∀ᶠ n in l, Balanced (D n) (Q n) ∧
      (critical (D n) (Q n)).ncard=D n ∧ ¬Harmonic (D n) (Q n)) :
    ((1/π : ℝ) : EReal)≤liminf
      (fun n => ((lostDirections (D n) (Q n)/Real.sqrt (D n*log (D n)) : ℝ) : EReal)) l := by
  apply liminf_real_lower
  intro b hb
  rcases le_or_gt b 0 with hv|hv
  · exact Eventually.of_forall (fun _ => hv.trans (by positivity))
  filter_upwards [he,hd.eventually (eventually_ge_atTop 6),hd.eventually (exterior_eventual hv hb)]
    with n hn hi hj
  obtain ⟨r,hr,hl,hk⟩ := hn.1.missing_arcs hi hn.2.1 hn.2.2
  exact hj _ r hr hl hk

theorem local_log_loss {D : ℕ → ℕ} {Q : ℕ → ℝ[X]} (hd : Tendsto D atTop atTop)
    (he : ∀ n, LocalMaximum (D n) (Q n) ∧
      (critical (D n) (Q n)).ncard=D n ∧ ¬Harmonic (D n) (Q n)) :
    ((1/π : ℝ) : EReal)≤liminf
      (fun n => ((lostDirections (D n) (Q n)/Real.sqrt (D n*log (D n)) : ℝ) : EReal)) atTop :=
  balanced_log_loss hd (Eventually.of_forall (fun n => ⟨(he n).1.balanced,(he n).2⟩))

end
end StructureCompetition.BinaryForms
