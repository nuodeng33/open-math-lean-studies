module

public import StructureCompetition.PencilSelection.AnalyticEnd

/-!
# A local finite rule with fixed first original position

PENCIL-SELECTION.md §3. Choose the first position in the interior
of the joint analytic neighborhood, on the positive side of the root.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff

variable {D : Chart} {P : Prefix} {a τ x : ℝ} {b : ℝ → ℝ}

theorem EndGuard.persistence (h : EndGuard D P τ x (b τ)) (hb : ContinuousAt b τ)
    {R : ℝ} (hs : R < |x-1/D.other P x (b τ)|) :
    ∀ᶠ t in 𝓝 τ, EndGuard D P t x (b t) ∧ R < |x-1/D.other P x (b t)| := by
  have hy : ContinuousAt (fun t => D.other P x (b t)) τ := continuousAt_const.mul hb
  have hp := (reverse_p D P).continuousAt.comp hy
  have hw := wedge_at (continuousAt_const (y := (D.fiber P x).b))
    ((reverse_b D P).continuousAt.comp hy)
  have hk : ContinuousAt (fun t => D.den P t x (b t)) τ :=
    continuousAt_const.sub (continuousAt_id.mul hy)
  have hd : ContinuousAt (fun t : ℝ => x-t) τ := continuousAt_const.sub continuousAt_id
  have hr : ContinuousAt (fun t => |x-1/D.other P x (b t)|) τ :=
    (continuousAt_const.sub (continuousAt_const.div hy h.second)).abs
  filter_upwards [hd.eventually_ne h.away,hk.eventually_ne h.den,hw.eventually_ne h.det,
    continuousAt_const.eventually_lt hp h.last,hy.eventually_ne h.second,
    continuousAt_const.eventually_lt hr hs] with t hd' hk' hw' hp' hy' hs'
  exact ⟨⟨hd',hk',hw',h.first,hp',hy'⟩,hs'⟩

theorem GoodRoot.local_branch (h : GoodRoot D P a) (hh : P.h ≠ 0) (hd : a-τ ≠ 0) (R : ℝ) :
    ∃ (x : ℝ) (b : ℝ → ℝ), ContDiffAt ℝ ω b τ ∧
      ∀ᶠ t in 𝓝 τ, EndGuard D P t x (b t) ∧
        R < |x-1/D.other P x (b t)| ∧ D.remaining P t x (b t) = 0 := by
  obtain ⟨g,hg,hc,he⟩ := h.branch hh hd
  have hf : Tendsto (fun y => (τ,y)) (𝓝 a) (𝓝 (τ,a)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hm : Tendsto (fun y => (y,g (τ,y))) (𝓝 a) (𝓝 (a,D.endRoot P τ a)) := by
    rw [← hg]
    exact tendsto_id.prodMk_nhds (hc.continuousAt.tendsto.comp hf)
  have hv := hm.eventually (h.neighborhood hd (h.endRoot_ne hh hd) R)
  obtain ⟨x,hx,hx₁,hx₂⟩ := (h.positive_near.and_eventually ((hf.eventually (eventually_eventually_nhds.mpr he)).and hv)).exists
  have hb : ContDiffAt ℝ ω (fun t => g (t,x)) τ :=
    hx₁.self_of_nhds.2.comp τ (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨hguard,hsep⟩ := hx₂.2 hx
  refine ⟨x,fun t => g (t,x),hb,?_⟩
  have ht : Tendsto (fun t => (t,x)) (𝓝 τ) (𝓝 (τ,x)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hguard.persistence hb.continuousAt hsep,ht.eventually hx₁]
    with t hg' hr
  exact ⟨hg'.1,hg'.2,hr.1⟩

end
end StructureCompetition.PencilSelection
