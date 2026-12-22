module

public import StructureCompetition.PencilSelection.EndSequence

/-!
# A choice of midpoint for all sufficiently large separations

PARALLEL-REPAIR.md §3. Approximating the infimum distance to the
limiting midpoint up to 1/R gives a converging family directly
from the local crossing, without invoking uniqueness.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem nearby_choice (H : ℝ → ℝ → Prop) (p : ℝ)
    (h : ∀ ε > 0, ∀ᶠ r in atTop, ∃ m, H r m ∧ dist m p < ε) :
    ∃ m : ℝ → ℝ, Tendsto m atTop (𝓝 p) ∧ ∀ᶠ r in atTop, H r (m r) := by
  let S (r : ℝ) := {x : ℝ | ∃ m, H r m ∧ dist m p = x}
  have h₁ (r : ℝ) : ∃ m, 0 < r → (S r).Nonempty →
      H r m ∧ dist m p < sInf (S r) + r⁻¹ := by
    by_cases he : 0 < r ∧ (S r).Nonempty
    · obtain ⟨x,⟨m,hm,rfl⟩,hx⟩ := exists_lt_of_csInf_lt he.2
        (lt_add_of_pos_right _ (inv_pos.mpr he.1))
      exact ⟨m,fun _ _ => ⟨hm,hx⟩⟩
    exact ⟨p,fun hr hs => (he ⟨hr,hs⟩).elim⟩
  choose m hm using h₁
  refine ⟨m,Metric.tendsto_nhds.mpr ?_,?_⟩
  · intro ε hε
    have he := half_pos hε
    filter_upwards [h _ he,eventually_gt_atTop (0:ℝ),
      tendsto_inv_atTop_zero.eventually (gt_mem_nhds he)] with r hx hr hi
    obtain ⟨x,hx,hd⟩ := hx
    have hs : dist x p ∈ S r := ⟨x,hx,rfl⟩
    have hb : BddBelow (S r) := ⟨0,fun _ ⟨_,_,heq⟩ => heq ▸ dist_nonneg⟩
    exact (hm r hr ⟨_,hs⟩).2.trans (by linarith only [hi,hd,csInf_le hb hs])
  filter_upwards [h 1 one_pos,eventually_gt_atTop (0:ℝ)] with r hx hr
  obtain ⟨x,hx,_⟩ := hx
  exact (hm r hr ⟨_,x,hx,rfl⟩).1

variable {D : Chart} {P : Prefix} {m w : ℝ} {F G : ℝ[X]}

theorem GoodInfinity.midpoints (h : GoodInfinity D P) (hh : P.h ≠ 0) :
    ∃ m : ℝ → ℝ, Tendsto m atTop (𝓝 (D.midpoint P)) ∧
      ∀ᶠ r in atTop, D.lastEquation P (m r) r⁻¹ = 0 ∧ ParallelGuard D P (m r) r⁻¹ := by
  apply nearby_choice (fun r m => D.lastEquation P m r⁻¹ = 0 ∧ ParallelGuard D P m r⁻¹)
  intro ε hε
  have hs := h.solve hh (U := fun z => dist z.2 (D.midpoint P) < ε)
    ((continuous_snd.tendsto ((0:ℝ),D.midpoint P)).eventually (Metric.ball_mem_nhds _ hε))
  filter_upwards [tendsto_inv_atTop_zero.eventually hs] with r hr
  obtain ⟨m,he,hg,hm⟩ := hr
  exact ⟨m,⟨he,hg⟩,hm⟩

def Chart.upperError (D : Chart) (P : Prefix) (m w : ℝ) :=
  (D.fiber P (m+1/w)).error P (D.sPlus P m w)

theorem ParallelGuard.adjusted (h : ParallelGuard D P m w) (he : D.lastEquation P m w = 0)
    (hw : w ≠ 0) (hh : P.h ≠ 0) (hr : Realizes P F G D) :
    let d := D.upperError P m w
    d ∈ P.D ∧ mark P (F+d) G (m+1/w) ∧ mark P (F+d) G (m-1/w) := by
  have ha := h.plus
  have hb := h.minus
  have hs := h.same he
  rw [plus_scale D P m hw] at ha hs
  rw [minus_scale D P m hw] at hb hs
  rw [Entry.scale_error (pow_ne_zero _ hw),Entry.scale_error (pow_ne_zero _ hw)] at hs
  have hz := mul_left_cancel₀ (C_ne_zero.mpr (pow_ne_zero _ hw)) hs
  refine ⟨error_mem _ _ _,repaired P hh (Entry.scaled_positive (sq_nonneg _) ha)
    (D.sPlus P m w) (hr _),?_⟩
  rw [Chart.upperError,hz]
  exact repaired P hh (Entry.scaled_positive (sq_nonneg _) hb) _ (hr _)

end
end StructureCompetition.PencilSelection
