module

public import StructureCompetition.PencilSelection.Prescription

/-!
# An analytic prescription near every finite direction

PENCIL-SELECTION.md §3. Use the unshifted pencil positions.
The two low errors are -τ times the adjusted lower correction and
the adjusted lower correction itself.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


def Chart.finitePlan (D : Chart) (P : Prefix) (τ x b : ℝ) : Prescription :=
  ⟨x,1/D.other P x b,D.nearSlope P τ x b,D.farSlope P τ x b,
    C (-τ)*D.adjust P τ x b,D.adjust P τ x b⟩

variable {D : Chart} {P : Prefix} {τ x b R : ℝ}

theorem EndGuard.adjust_rows (h : EndGuard D P τ x b) (hh : P.h ≠ 0)
    (he : D.remaining P τ x b = 0) :
    C (x-τ)*D.adjust P τ x b = (D.fiber P x).error P (D.nearSlope P τ x b) ∧
    C (1/D.other P x b-τ)*D.adjust P τ x b =
      (D.fiber P (1/D.other P x b)).error P (D.farSlope P τ x b) := by
  have hx : C (x-τ)*D.adjust P τ x b = (D.fiber P x).error P (D.nearSlope P τ x b) := by
    rw [Chart.adjust,← mul_assoc,← map_mul,mul_inv_cancel₀ h.away,map_one,one_mul]
  refine ⟨hx,?_⟩
  apply mul_left_cancel₀ (C_ne_zero.mpr (mul_ne_zero h.away h.second))
  rw [← h.equal_error hh he,← mul_assoc,← map_mul,
    show (x-τ)*D.other P x b*(1/D.other P x b-τ) = D.den P τ x b*(x-τ) by
      have hy := h.second
      unfold Chart.den
      field_simp,map_mul,mul_assoc,hx]

theorem EndGuard.fit (h : EndGuard D P τ x b) (hh : P.h ≠ 0)
    (he : D.remaining P τ x b = 0) (hr : max R 0 < |x-1/D.other P x b|) :
    Fit P D R (1,τ) (D.finitePlan P τ x b) := by
  obtain ⟨hs,hp⟩ := max_lt_iff.mp hr
  have hd := adjust_mem D P τ x b
  refine ⟨sub_ne_zero.mp (abs_pos.mp hp),hs,h.first,reverse_positive D P h.second h.last,
    mul_C_mem _ hd,hd,?_,?_,?_⟩
  · simp [Chart.finitePlan]
  · simpa only [Chart.finitePlan,← add_mul,← map_add,neg_add_eq_sub] using
      (h.adjust_rows hh he).1
  simpa only [Chart.finitePlan,← add_mul,← map_add,neg_add_eq_sub] using
    (h.adjust_rows hh he).2

theorem EndGuard.analytic {g : ℝ → ℝ} (h : EndGuard D P τ x (g τ)) (hh : P.h ≠ 0)
    (hc : ContDiffAt ℝ ω g τ) :
    AnalyticPlan (fun t => D.finitePlan P t x (g t)) τ := by
  obtain ⟨hl,hr,_⟩ := analytic_scales (D := D) (P := P) contDiffAt_id contDiffAt_const
    hc h.away h.den h.last.ne' h.det
  have hx : ContDiffAt ℝ ω (fun t => D.nearSlope P t x (g t)) τ := hl.div_const _
  have hy : ContDiffAt ℝ ω (fun t => D.farSlope P t x (g t)) τ :=
    contDiffAt_const.add (hc.mul hr)
  have hz : ContDiffAt ℝ ω (fun t => D.other P x (g t)) τ := contDiffAt_const.mul hc
  have he : AnalyticRows (fun t => D.adjust P t x (g t)) τ :=
    ((EntryAnalytic.const (D.fiber P x)).error P hh h.first.ne' hx).scale
      ((contDiffAt_const.sub contDiffAt_id).inv h.away)
  exact ⟨contDiffAt_const,contDiffAt_const.div hz h.second,hx,hy,
    he.scale contDiffAt_id.neg,he⟩

theorem GoodRoot.local_plan {a : ℝ} (h : GoodRoot D P a) (hh : P.h ≠ 0)
    (hd : a-τ ≠ 0) (R : ℝ) :
    ∃ f : ℝ → Prescription, ∀ᶠ t in 𝓝 τ, Fit P D R (1,t) (f t) ∧ AnalyticPlan f t := by
  obtain ⟨x,g,hc,he⟩ := h.local_branch hh hd (max R 0)
  refine ⟨fun t => D.finitePlan P t x (g t),?_⟩
  filter_upwards [he,hc.eventually (by simp)] with t ht hct
  exact ⟨ht.1.fit hh ht.2.2 ht.2.1,ht.1.analytic hh hct⟩

end
end StructureCompetition.PencilSelection
