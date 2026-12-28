module

public import StructureCompetition.PencilSelection.Adjusted
public import StructureCompetition.PencilSelection.Sequence

/-!
# Limits of normalized actual corrections

PENCIL-SELECTION.md (3). Coefficientwise limits are taken in the
fixed three dimensional discrepancy space, before passing modulo V.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

theorem limit_correct (P : Prefix) {l : ℕ → Pair} {u : Pair} {w : ℕ → ℝ} {z : ℝ}
    (hl : Tendsto l atTop (𝓝 u)) (hw : Tendsto w atTop (𝓝 z)) :
    CoeffLimit (fun n => correct P (l n) (w n)) (correct P u z) := by
  have h₁ := (continuous_fst.tendsto u).comp hl
  have h₂ := (continuous_snd.tendsto u).comp hl
  exact (((limit_const (P.L * X^2)).C_mul
    ((h₁.add (hw.const_mul P.displacement.1)).neg.div_const 2)).add
      ((limit_const (P.L * X)).C_mul
        ((h₂.add (hw.const_mul P.displacement.2)).neg.div_const 2))).add
    ((limit_const (X^3)).C_mul (hw.neg.div_const 2))

variable {D : Chart} {P : Prefix} {τ a b : ℝ} {z : ℕ → Pair}

theorem GoodRoot.first_limit (h : GoodRoot D P a) (τ b : ℝ) :
    ContinuousAt (fun u : Pair => D.firstScale P τ u.1 u.2) (a,b) := by
  have hy : Continuous (fun u : Pair => D.other P u.1 u.2) :=
    other_continuous D P continuous_fst continuous_snd
  have hden : Continuous (fun u : Pair => D.den P τ u.1 u.2) :=
    continuous_const.sub (continuous_const.mul hy)
  have hmass : Continuous (D.mass P) := (fiber_b D P).fst.mul (fiber_b D P).snd
  have hden' : D.den P τ a b ≠ 0 := by rw [h.den_one]; exact one_ne_zero
  have hrp : (D.rev P (D.other P a b)).p ≠ 0 := by
    rw [h.other_zero,reverse_at_zero]
    exact one_ne_zero
  have hdet : wedge (D.fiber P a).b (D.rev P (D.other P a b)).b ≠ 0 := by
    rw [h.other_zero,reverse_at_zero]
    exact h.det
  have he := (edge_line_continuous D P hrp).comp (x := (a,b)) hy.continuousAt
  have hx : ContinuousAt (fun z : Pair => z.1) (a,b) := continuous_fst.continuousAt
  have hp := (fiber_p D P).continuousAt.comp hx
  have hb := (fiber_b D P).continuousAt.comp hx
  have hv := (fiber_z D P).continuousAt.comp hx
  have hw := (fiber_w D P).continuousAt.comp hx
  have hm := hmass.continuousAt.comp hx
  have hd : ContinuousAt (fun _ : Pair => P.displacement) (a,b) := continuousAt_const
  have hr : ContinuousAt (fun u : Pair => D.rhs P τ u.1 u.2) (a,b) :=
    ((hp.smul (hv.sub (hw.smul hd))).add (hm.smul hd)).add
      (((hp.mul (hx.sub continuousAt_const)).div hden.continuousAt hden').smul he)
  have hyb := (reverse_b D P).continuousAt.comp (x := (a,b)) hy.continuousAt
  exact (wedge_at hr hyb).div (wedge_at hb hyb) hdet

theorem GoodRoot.ray_limit (h : GoodRoot D P a) (hd : a-τ ≠ 0)
    (hz : Tendsto z atTop (𝓝 (a,b))) :
    CoeffLimit (fun n => D.scaledError P τ (z n).1 (z n).2) (D.ray P τ a) := by
  have hx : Tendsto (fun n => (z n).1) atTop (𝓝 a) := (continuous_fst.tendsto _).comp hz
  have hp := ((fiber_p D P).tendsto _).comp hx
  have hb := ((fiber_b D P).tendsto _).comp hx
  have hv := ((fiber_z D P).tendsto _).comp hx
  have hw := ((fiber_w D P).tendsto _).comp hx
  have hu := (h.first_limit τ b).tendsto.comp hz
  have hmass : Continuous (D.mass P) := (fiber_b D P).fst.mul (fiber_b D P).snd
  have hm := (hmass.tendsto _).comp hx
  have hd' : Tendsto (fun _ : ℕ => P.displacement) atTop (𝓝 P.displacement) :=
    tendsto_const_nhds
  rw [← h.scaled_at hd b]
  exact (limit_correct P (((hu.smul hb).sub (hp.smul (hv.sub (hw.smul hd')))).sub
    (hm.smul hd')) ((hm.sub (hp.mul hw)).sub ((hu.pow 2).const_mul (P.h/2)))).C_mul
    (((hx.sub_const τ).pow 3).inv₀ (pow_ne_zero _ hd))

end
end StructureCompetition.PencilSelection
