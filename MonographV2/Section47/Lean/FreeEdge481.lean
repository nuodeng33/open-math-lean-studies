import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Push a neighborhood through a free edge, keeping the prescribed set fixed. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Metric Set Topology
noncomputable section

def Escapes {X : Type} [TopologicalSpace X] (D : Set X) (x : X) : Prop :=
  ∃ H : C(unitInterval × X, X), (∀ y, H (0,y) = y) ∧
    (∀ t y, y ∈ D → H (t,y) = y) ∧ (∀ y, H (1,y) ≠ x)

theorem escape_in_chart {X E : Type} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set X} (hD : IsClosed D) {B : Set E} (hB : Convex ℝ B)
    (τ : E →L[ℝ] ℝ) (hτ : ∀ z ∈ B, 0 ≤ τ z)
    (z u : E) (hz : z ∈ B) (hz0 : τ z = 0) (hu : u ∈ B) (hu0 : 0 < τ u)
    (P : E → X) (ψ : X → E) (V : Set X) (hV : IsOpen V)
    (hP : ContinuousOn P B) (hψ : ContinuousOn ψ V)
    (hleft : ∀ a ∈ B, ψ (P a) = a) (hmap : ∀ y ∈ V, ψ y ∈ B)
    (hright : ∀ y ∈ V, P (ψ y) = y) (he : P z ∈ V) (hn : P z ∉ D) :
    Escapes D (P z) := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((hV.inter hD.isOpen_compl).mem_nhds (show P z ∈ V ∩ Dᶜ from ⟨he, hn⟩))
  let d : unitInterval × X → ℝ := fun w => dist w.2 (P z)
  let a : unitInterval × X → ℝ := fun w => w.1.val * ((r - d w) / r)
  let S := {w : unitInterval × X | d w ≤ r}
  let b : unitInterval × X → E := fun w => (1 - a w) • ψ w.2 + a w • u
  have near (w) (hw : w ∈ S) : w.2 ∈ V ∩ Dᶜ := hsub hw
  have pos (w) (hw : w ∈ S) : 0 ≤ a w :=
    mul_nonneg w.1.property.1 (div_nonneg (sub_nonneg.mpr hw) hr.le)
  have small (w) (hw : w ∈ S) : a w ≤ 1 := by
    have hd : 0 ≤ d w := dist_nonneg
    have hq : (r - d w) / r ≤ 1 := (div_le_one hr).mpr (sub_le_self _ hd)
    exact (mul_le_of_le_one_left (div_nonneg (sub_nonneg.mpr hw) hr.le)
      w.1.property.2).trans hq
  have inside (w) (hw : w ∈ S) : b w ∈ B :=
    hB (hmap _ (near w hw).1) hu (sub_nonneg.mpr (small w hw)) (pos w hw)
      (sub_add_cancel 1 (a w))
  have hd : Continuous d := continuous_snd.dist continuous_const
  have ha : Continuous a :=
    (continuous_subtypeVal.comp continuous_fst).mul ((continuous_const.sub hd).div_const _)
  have hb : ContinuousOn b S :=
    ((continuous_const.sub ha).continuousOn.smul
      (hψ.comp continuous_snd.continuousOn fun w hw => (near w hw).1)).add
        (ha.continuousOn.smul continuousOn_const)
  have eq (w) (hw : w ∈ S) (hw0 : a w = 0) : P (b w) = w.2 := by
    simp only [b, hw0, sub_zero, one_smul, zero_smul, add_zero]
    exact hright _ (near w hw).1
  let f : unitInterval × X → X := fun w => if d w ≤ r then P (b w) else w.2
  have hc : Continuous f := by
    refine continuous_if_le hd continuous_const (hP.comp hb (fun w hw => inside w hw))
      continuous_snd.continuousOn (fun w hw => eq w hw.le ?_)
    simp [a, hw]
  refine ⟨⟨f,hc⟩, ?_, ?_, ?_⟩
  · intro y
    change f (0,y) = y
    unfold f
    split
    · rename_i hw
      exact eq _ hw (by simp [a])
    · rfl
  · intro t y hy
    change f (t,y) = y
    exact ite_eq_right (fun hw => (near (t,y) hw).2 hy)
  · intro y
    change f (1,y) ≠ P z
    unfold f
    split
    · rename_i hw
      intro h
      by_cases hw0 : a (1,y) = 0
      · have heq : y = P z := (eq _ hw hw0).symm.trans h
        subst y
        simp [a, d, hr.ne'] at hw0
      have hp : 0 < a (1,y) := lt_of_le_of_ne (pos _ hw) (Ne.symm hw0)
      have ht : 0 < τ (b (1,y)) := by
        unfold b
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (small _ hw))
          (hτ _ (hmap _ (near _ hw).1))) (mul_pos hp hu0)
      have hz' : b (1,y) = z :=
        (hleft _ (inside _ hw)).symm.trans ((congrArg ψ h).trans (hleft z hz))
      rw [hz', hz0] at ht
      exact lt_irrefl _ ht
    · rename_i hw
      intro h
      exact hw (by simp [d, show y = P z from h, hr.le])

theorem escapes_near {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {D : Set X} {x : X} (h : Escapes D x) :
    ∀ᶠ y in 𝓝 x, Escapes D y := by
  obtain ⟨H, h0, hD, hn⟩ := h
  have hc : Continuous fun y => H (1,y) :=
    H.continuous.comp (continuous_const.prodMk continuous_id)
  have hx : x ∉ range (fun y => H (1,y)) := by
    rintro ⟨y, hy⟩
    exact hn _ hy
  filter_upwards [(isCompact_range hc).isClosed.isOpen_compl.mem_nhds hx] with y hy
  exact ⟨H, h0, hD, fun z hz => hy ⟨z,hz⟩⟩


theorem escape_half {X E : Type} [MetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D : Set X} (hD : IsClosed D)
    (τ : E →L[ℝ] ℝ) (dir z : E) (hd : τ dir = 1) (hz : τ z = 0)
    (r : ℝ) (hr : 0 < r)
    (P : E → X) (ψ : X → E) (V : Set X) (hV : IsOpen V)
    (hP : ContinuousOn P (closedBall z r ∩ {x | 0 ≤ τ x})) (hψ : ContinuousOn ψ V)
    (hleft : ∀ a ∈ closedBall z r ∩ {x | 0 ≤ τ x}, ψ (P a) = a)
    (hmap : ∀ y ∈ V, ψ y ∈ closedBall z r ∩ {x | 0 ≤ τ x})
    (hright : ∀ y ∈ V, P (ψ y) = y) (he : P z ∈ V) (hn : P z ∉ D) :
    Escapes D (P z) := by
  have hc : Continuous fun t : ℝ => z + t • dir := by fun_prop
  have h0 : closedBall z r ∈ 𝓝 (z + (0 : ℝ) • dir) := by
    simpa using (closedBall_mem_nhds z hr)
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt (x := 0) h0)
  have hpos : 0 < ε/2 := half_pos hε
  have hu : z + (ε/2) • dir ∈ closedBall z r :=
    hsub (show ε/2 ∈ ball (0 : ℝ) ε by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hpos]
      exact half_lt_self hε)
  have ht : 0 < τ (z + (ε/2) • dir) := by
    rw [map_add, map_smul, hz, hd, zero_add, smul_eq_mul, mul_one]
    exact hpos
  have hB : Convex ℝ (closedBall z r ∩ {x | 0 ≤ τ x}) :=
    (convex_closedBall _ _).inter (convex_halfSpace_ge τ.toLinearMap.isLinear _)
  exact escape_in_chart hD hB τ (fun _ h => h.2) z _ ⟨mem_closedBall_self hr.le, hz.ge⟩
    hz ⟨hu, ht.le⟩ ht P ψ V hV hP hψ hleft hmap hright he hn

#print axioms escape_half
#print axioms Escapes
#print axioms escape_in_chart
#print axioms escapes_near
end
end MultiplicationBudget.DropUnion.Twisted481
