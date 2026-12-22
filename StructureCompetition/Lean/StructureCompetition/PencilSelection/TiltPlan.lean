module

public import StructureCompetition.PencilSelection.FinitePlan

/-!
# Undo the cross-multiplication in the tilted chart

PENCIL-SELECTION.md §3. At position x the error in the
original pencil is (1-sx)d. The correction e=-sd therefore keeps
the prescribed direction sF+G throughout its neighborhood.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def Chart.tiltError (D : Chart) (P : Prefix) (m w s : ℝ) :=
  C (factorAt s (m+1/w))⁻¹ * (D.fiber P (m+1/w)).error P (D.leftSlope P m w (s/w^2))

def Chart.tiltPlan (D : Chart) (P : Prefix) (m w s : ℝ) : Prescription :=
  ⟨m+1/w,m-1/w,D.leftSlope P m w (s/w^2),D.rightSlope P m w (s/w^2),
    D.tiltError P m w s,C (-s)*D.tiltError P m w s⟩

variable {D : Chart} {P : Prefix} {m w s R : ℝ}

theorem TiltGuard.positive (h : TiltGuard D P m w (s/w^2)) (hw : w ≠ 0) :
    0 < factorAt s (m+1/w) ∧ 0 < factorAt s (m-1/w) := by
  simpa only [mul_div_cancel₀ _ (pow_ne_zero 2 hw)] using h.divisors hw

theorem TiltGuard.conditions (h : TiltGuard D P m w (s/w^2)) (hw : w ≠ 0)
    (he : D.tiltEquation P m w (s/w^2) = 0) :
    0 < (D.fiber P (m+1/w)).p ∧ 0 < (D.fiber P (m-1/w)).p ∧
    C (factorAt s (m-1/w)) * (D.fiber P (m+1/w)).error P (D.leftSlope P m w (s/w^2)) =
      C (factorAt s (m+1/w)) * (D.fiber P (m-1/w)).error P (D.rightSlope P m w (s/w^2)) := by
  have hx := h.plus
  have hy := h.minus
  have hz := h.same he
  rw [leftE_fiber _ _ _ _ hw,mul_div_cancel₀ _ (pow_ne_zero 2 hw)] at hx hz
  rw [rightE_fiber _ _ _ _ hw,mul_div_cancel₀ _ (pow_ne_zero 2 hw)] at hy hz
  obtain ⟨hu,hv⟩ := h.positive hw
  have ha := mul_pos (sq_pos_of_ne_zero hw) hv
  have hb := mul_pos (sq_pos_of_ne_zero hw) hu
  refine ⟨Entry.scaled_positive ha.le hx,Entry.scaled_positive hb.le hy,?_⟩
  rw [Entry.scale_error ha.ne',Entry.scale_error hb.ne',map_mul,map_mul,mul_assoc,mul_assoc] at hz
  exact mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero 2 hw)) hz

theorem TiltGuard.fit (h : TiltGuard D P m w (s/w^2)) (hw : w ≠ 0)
    (hr : R < 2*(1/w)) (hp : 0 < 1/w) (he : D.tiltEquation P m w (s/w^2) = 0) :
    Fit P D R (s,1) (D.tiltPlan P m w s) := by
  obtain ⟨hx,hy,hz⟩ := h.conditions hw he
  have ha := (h.positive hw).1.ne'
  have hd : D.tiltError P m w s ∈ P.D := mul_C_mem _ (error_mem _ _ _)
  have hm (t : ℝ) : D.tiltError P m w s+C t*(C (-s)*D.tiltError P m w s) =
      C (factorAt s t)*D.tiltError P m w s := by
    rw [factorAt,map_sub,map_one,map_mul,map_neg]
    ring
  have hl : C (factorAt s (m+1/w))*D.tiltError P m w s =
      (D.fiber P (m+1/w)).error P (D.leftSlope P m w (s/w^2)) := by
    rw [Chart.tiltError,← mul_assoc,← map_mul,mul_inv_cancel₀ ha,map_one,one_mul]
  refine ⟨show m+1/w ≠ m-1/w by linarith,
    (show R < m+1/w-(m-1/w) by linarith).trans_le (le_abs_self _),hx,hy,hd,
    mul_C_mem _ hd,?_,?_,?_⟩
  · simp [Chart.tiltPlan]
  · exact (hm _).trans hl
  refine (hm _).trans ?_
  apply mul_left_cancel₀ (C_ne_zero.mpr ha)
  rw [mul_left_comm,hl]
  exact hz

theorem TiltGuard.analytic_plan {g : ℝ → ℝ} (h : TiltGuard D P (g s) w (s/w^2)) (hh : P.h ≠ 0)
    (hw : w ≠ 0) (he : D.tiltEquation P (g s) w (s/w^2) = 0) (hg : ContDiffAt ℝ ω g s) :
    AnalyticPlan (fun t => D.tiltPlan P (g t) w t) s := by
  obtain ⟨hl,hr,_⟩ := h.analytic hg contDiffAt_const (contDiffAt_id.div_const _)
  have hx : ContDiffAt ℝ ω (fun t => g t+1/w) s := hg.add contDiffAt_const
  have hc : ContDiffAt ℝ ω (fun t => factorAt t (g t+1/w)) s :=
    contDiffAt_const.sub (contDiffAt_id.mul hx)
  have hd : AnalyticRows (fun t => D.tiltError P (g t) w t) s :=
    ((analytic_fiber D P hx).error P hh (h.conditions hw he).1.ne' hl).scale
      (hc.inv (h.positive hw).1.ne')
  exact ⟨hx,hg.sub contDiffAt_const,hl,hr,hd,hd.scale contDiffAt_id.neg⟩

theorem GoodInfinity.local_plan (h : GoodInfinity D P) (hh : P.h ≠ 0) (R : ℝ) :
    ∃ f : ℝ → Prescription, ∀ᶠ s in 𝓝 (0:ℝ), Fit P D R (s,1) (f s) ∧ AnalyticPlan f s := by
  obtain ⟨w,g,hw,hr,hp,he⟩ := h.local_tilt hh R
  refine ⟨fun s => D.tiltPlan P (g s) w s,?_⟩
  filter_upwards [he] with s hs
  exact ⟨hs.2.1.fit hw hr hp hs.2.2,hs.2.1.analytic_plan hh hw hs.2.2 hs.1⟩

end
end StructureCompetition.PencilSelection
