module

public import RankCompetition.NR01.TransferFree

/-! The unit circle detects exactly the boundary projections that
are vertices of the polygon. The lift itself may have repeated images. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Gon

variable {n r : ℕ}

lemma polar_pos (z : ℂ) :
    ∃ t : ℝ, 0 ≤ t ∧ t < 2 * π ∧ ‖z‖ * cos t = z.re ∧ ‖z‖ * sin t = z.im := by
  by_cases ht : 0 ≤ z.arg
  · exact ⟨z.arg,ht,by linarith [Complex.arg_le_pi z, pi_pos],
      Complex.norm_mul_cos_arg z,Complex.norm_mul_sin_arg z⟩
  exact ⟨z.arg + 2*π, by linarith [Complex.neg_pi_lt_arg z, pi_pos], by linarith,
    by rw [cos_add_two_pi,Complex.norm_mul_cos_arg],
    by rw [sin_add_two_pi,Complex.norm_mul_sin_arg]⟩

lemma angle_sector (hn : 3 ≤ n) {t : ℝ} (h₀ : 0 ≤ t) (ht : t < 2 * π) :
    ∃ i : Fin n, ray i ≤ t ∧ t < ray i + 2 * theta n := by
  have hp : 0 < 2 * theta n := mul_pos (by norm_num) (positive_step (by omega))
  let m := ⌊t / (2 * theta n)⌋₊
  have hm : (m : ℝ) ≤ t / (2 * theta n) := Nat.floor_le (div_nonneg h₀ hp.le)
  have hm' : t / (2 * theta n) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h : (m : ℝ) < n := hm.trans_lt ((div_lt_iff₀ hp).mpr (by
    linear_combination ht - 2 * full_turn (n := n) (by omega)))
  refine ⟨⟨m,by exact_mod_cast h⟩,?_,?_⟩
  · change 2 * (m : ℝ) * theta n ≤ t
    linarith [(le_div_iff₀ hp).mp hm]
  change t < 2 * (m : ℝ) * theta n + 2 * theta n
  linarith [(div_lt_iff₀ hp).mp hm']

lemma disk_or_root (hn : 3 ≤ n) (z : ℂ)
    (he : ∀ i : Fin n, cos (axis i) * z.re + sin (axis i) * z.im ≤ cos (theta n)) :
    z.re^2 + z.im^2 < 1 ∨ ∃ j : Fin n, z = root j := by
  obtain ⟨t,h₀,ht,hr,hi⟩ := polar_pos z
  obtain ⟨i,hl,hu⟩ := angle_sector hn h₀ ht
  have hb : ‖z‖ * cos |t - axis i| ≤ cos (theta n) := by
    rw [cos_abs,cos_sub]
    have hz := he i
    rw [← hr,← hi] at hz
    convert hz using 1
    ring
  rcases hl.eq_or_lt with ht' | ht'
  · have hc : cos |t - axis i| = cos (theta n) := by
      rw [cos_abs,axis,← ht',sub_add_cancel_left,cos_neg]
    rw [hc] at hb
    have hle : ‖z‖ ≤ 1 :=
      (mul_le_mul_iff_left₀ (Gon.cos_pos hn)).mp (by simpa using hb)
    rcases hle.eq_or_lt with h | h
    · refine Or.inr ⟨i,Complex.ext ?_ ?_⟩
      · rw [← hr,h,one_mul,root_re,ht']
      rw [← hi,h,one_mul,root_im,ht']
    left
    have hh := (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr h
    rw [Complex.sq_norm,Complex.normSq_apply] at hh
    simpa only [sq,one_mul] using hh
  have hc : cos (theta n) < cos |t - axis i| := by
    apply Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _)
    · linarith [theta_lt hn,pi_pos]
    rw [abs_lt]
    unfold axis
    constructor <;> linarith
  have h : ‖z‖ < 1 :=
    (mul_lt_mul_iff_left₀ ((Gon.cos_pos hn).trans hc)).mp (by simpa using hb.trans_lt hc)
  left
  have hh := (sq_lt_sq₀ (norm_nonneg z) zero_le_one).mpr h
  rw [Complex.sq_norm,Complex.normSq_apply] at hh
  simpa only [sq,one_mul] using hh

variable [NeZero n]

def deficit (p : Pair n r) (x : LiftVertices p) :=
  1 - (p.project x.val).re^2 - (p.project x.val).im^2

lemma deficit_pos_or_root (hn : 3 ≤ n) (p : Pair n r) (x : LiftVertices p) :
    0 < deficit p x ∨ ∃ j : Fin n, p.project x.val = root j := by
  have hk (i : Fin n) : cos (axis i) * (p.project x.val).re +
      sin (axis i) * (p.project x.val).im ≤ cos (theta n) := by
    obtain ⟨hx,hm⟩ := (p.normalized hn _).mp x.property.1.1
    have hz := p.image_nn x.property.1.2 i.rev
    rw [coordinates hn (p.image_mem hx),rev_axis,cos_two_pi_sub,sin_two_pi_sub] at hz
    change 0 ≤ cos (theta n) * p.mass x.val - cos (axis i) * (p.project x.val).re +
      -sin (axis i) * (p.project x.val).im at hz
    rw [hm] at hz
    linarith
  exact (disk_or_root hn _ hk).imp (fun h => by unfold deficit;linarith) id

lemma deficit_zero {p : Pair n r} {x : LiftVertices p} {j : Fin n}
    (h : p.project x.val = root j) : deficit p x = 0 := by
  rw [deficit,h,root_re,root_im]
  linarith [cos_sq_add_sin_sq (ray j)]

lemma deficit_nonneg (hn : 3 ≤ n) (p : Pair n r) (x : LiftVertices p) :
    0 ≤ deficit p x := by
  rcases deficit_pos_or_root hn p x with h|⟨_,h⟩
  · exact h.le
  exact (deficit_zero h).symm.le

end RankCompetition.NR01.Transfer
