module

public import RankCompetition.NR01.TransferRadius
public import RankCompetition.NR01.TransferAngle

/-! A centered second order expansion at the bottom boundary. A single
expansion covers both the source and its complement. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset Filter
open scoped Topology

namespace RankCompetition.NR01.Transfer

abbrev Trace (f : ℝ → ℝ) (A : ℝ) := Tendsto f (𝓝[>] (0:ℝ)) (𝓝 A)

lemma trace_id : Trace id 0 := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

lemma trace_rad (d : ℝ) : Trace (rad d) |d| := by
  have h : Continuous (rad d) := by unfold rad; fun_prop
  have h₀ : Trace (rad d) (rad d 0) := h.continuousAt.continuousWithinAt
  rw [show rad d 0 = |d| by simp [rad,Real.sqrt_sq_eq_abs]] at h₀
  exact h₀

namespace Wave

structure Centered (w : Wave) (x k A : ℝ) : Prop where
  f : Trace (fun t => (w.F (x,t) - k)/t^2) A
  u : Trace (fun t => w.U (x,t)/t^2) 0
  v : Trace (fun t => (w.V (x,t) + k)/t^2) A
  a : Trace (fun t => w.X (x,t)/t^2) 0
  b : Trace (fun t => w.Y (x,t)/t^2) 0

end Wave

variable {x y c e : ℝ}

lemma endpoint_centered (h : x ≠ y) (he : x-y = e*|x-y|) :
    (endpoint y).Centered x (e/2) (-e / (4*|x-y|^2)) := by
  let d := x-y
  have hd : 0 < |d| := abs_pos.mpr (sub_ne_zero.mpr h)
  have h₀ := trace_rad d
  have h₁ : Trace (fun t => t/(2*(rad d t)^3)) 0 := by
    simpa only [id_eq,zero_div] using!
      trace_id.div (tendsto_const_nhds.mul (h₀.pow 3)) (by positivity : (2:ℝ)*|d|^3 ≠ 0)
  have h₂ : Trace (fun t => (-3*d*t^2)/(2*(rad d t)^5)) 0 := by
    simpa only [id_eq,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div] using!
      ((trace_id.pow 2).const_mul (-3*d)).div (tendsto_const_nhds.mul (h₀.pow 5))
        (by positivity : (2:ℝ)*|d|^5 ≠ 0)
  have h₃ : Trace (fun t => (arc (d/t) - e/2)/t^2) (-e/(4*|d|^2)) := by
    have hg : Trace (fun t => -e / (2 * rad d t * (rad d t + |d|)))
        (-e / (2*|d| * (|d| + |d|))) :=
      tendsto_const_nhds.div ((h₀.const_mul 2).mul (h₀.add_const _)) (by positivity)
    rw [show 4*|d|^2 = 2*|d| * (|d| + |d|) by ring]
    apply hg.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    have hr := rad_pos d ht'
    have hr' : 0 < rad d t + |d| := by positivity
    have ed : d = e*|d| := he
    rw [arc_eq d ht']
    field_simp
    have hsq : t^2 = (rad d t - |d|)*(rad d t + |d|) := by
      nlinarith only [rad_sq d t, sq_abs d]
    rw [hsq]
    linear_combination -(rad d t + |d|) * ed
  refine ⟨h₃, ?_, ?_, ?_, ?_⟩
  · apply h₁.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    change t / (2 * rad d t ^ 3) = arcA (d/t) / t^2
    rw [arcA_eq d ht']
    field_simp
  · have hv : Trace (fun t => -d/(2*(rad d t)^3) - (arc (d/t)-e/2)/t^2)
        (-e/(4*|d|^2)) := by
      have hg : Trace (fun t => -d/(2*(rad d t)^3)) (-d/(2*|d|^3)) :=
        tendsto_const_nhds.div ((h₀.pow 3).const_mul _) (by positivity)
      convert hg.sub h₃ using 2
      have ed : d = e*|d| := he
      field_simp
      linarith
    apply hv.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    change _ = (arcV (d/t) + e/2) / t^2
    unfold arcV
    rw [arcA_eq d ht']
    field_simp
    ring
  · apply h₂.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    change _ = arcB (d/t) / t^2
    rw [arcB_eq d ht']
    field_simp
  · have hy : Trace (fun t => -(t/(2*(rad d t)^3)) - (-3*d^2*t)/(2*(rad d t)^5)) 0 := by
      have hq : Trace (fun t => (-3*d^2*t)/(2*(rad d t)^5)) 0 := by
        simpa only [id_eq,mul_zero,zero_div] using! (trace_id.const_mul (-3*d^2)).div
          ((h₀.pow 5).const_mul _) (by positivity : (2:ℝ)*|d|^5 ≠ 0)
      simpa using! h₁.neg.sub hq
    apply hy.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    change _ = arcY (d/t) / t^2
    unfold arcY
    rw [arcA_eq d ht', arcB_eq d ht']
    field_simp

lemma beam_centered (c x e f : ℝ)
    (hl : x ≠ left c) (hr : x ≠ right c)
    (he : x-left c = e*|x-left c|) (hf : x-right c = f*|x-right c|) :
    ∃ A : ℝ, (beam c).Centered x (e/2-f/2) A := by
  have L := endpoint_centered hl he
  have R := endpoint_centered hr hf
  refine ⟨-e / (4*|x-left c|^2) - -f / (4*|x-right c|^2), ?_, ?_, ?_, ?_, ?_⟩
  · apply (L.f.sub R.f).congr
    intro t
    simp only [beam,span]
    ring
  · simpa only [beam,span,sub_div, sub_zero,Pi.sub_apply] using! L.u.sub R.u
  · apply (L.v.sub R.v).congr
    intro t
    simp only [beam,span]
    ring
  · simpa only [beam,span,sub_div, sub_zero,Pi.sub_apply] using! L.a.sub R.a
  · simpa only [beam,span,sub_div, sub_zero,Pi.sub_apply] using! L.b.sub R.b

lemma beam_inside (c : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (left c) (right c)) :
    ∃ A : ℝ, (beam c).Centered x 1 A := by
  simpa only [show (1:ℝ)/2-(-1)/2=1 by norm_num] using beam_centered c x 1 (-1) hx.1.ne' hx.2.ne
    (by rw [abs_of_pos (sub_pos.mpr hx.1)];ring)
    (by rw [abs_of_neg (sub_neg.mpr hx.2)];ring)

lemma beam_outside (c : ℝ) {x : ℝ} (hx : x < left c ∨ right c < x) :
    ∃ A : ℝ, (beam c).Centered x 0 A := by
  rcases hx with h | h
  · have h' := h.trans (left_lt_right c)
    simpa using! beam_centered c x (-1) (-1) h.ne h'.ne
      (by rw [abs_of_neg (sub_neg.mpr h)];ring)
      (by rw [abs_of_neg (sub_neg.mpr h')];ring)
  · have h' := (left_lt_right c).trans h
    simpa using! beam_centered c x 1 1 h'.ne' h.ne'
      (by rw [abs_of_pos (sub_pos.mpr h')];ring)
      (by rw [abs_of_pos (sub_pos.mpr h)];ring)

end RankCompetition.NR01.Transfer
