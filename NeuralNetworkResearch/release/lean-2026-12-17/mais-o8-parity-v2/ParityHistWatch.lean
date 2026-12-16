import ParityHistPhysical
/-! A single finite family contains both first-step tests and the
full-mask second test on every possible open sector. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset Metric
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
open MAIS.CoinLine.Parity.History
attribute [local irreducible] pattern live
set_option maxRecDepth 4096
variable {ι : Type} {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
  {mask : ι → Choice} {D : Dynamics ι}

open scoped Classical

abbrev Check (ι : Type) := ι × {i : Site // H i = 0} × Bool

def watch (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (mask : ι → Choice) (j : Check ι) (x : Box) : ℝ :=
  if j.2.2 then g (planeH b (guardNumerator η b (mask j.1) 1 x)) j.2.1.val
  else g (planeH b x.2.2) j.2.1.val

def offset (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (mask : ι → Choice) (j : Check ι) : ℝ :=
  if j.2.2 then g (planeH b (chartGradient η b (mask j.1))) j.2.1.val else 0

theorem watch_zero (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (mask : ι → Choice) (j : Check ι) (z : Box) (hz : z.1 = 0) :
    watch η b mask j z =
      guardA b j.2.1.val * z.2.2.1 + guardB b j.2.1.val * z.2.2.2 + offset η b mask j := by
  simp only [watch, offset, plane_gate_formula, guardNumerator, hz, zero_smul, one_smul,
    add_zero, Prod.fst_add, Prod.snd_add]
  split <;> ring

theorem watch_smooth (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (mask : ι → Choice) (j : Check ι) (x : Box) :
    ContDiffAt ℝ 1 (watch η b mask j) x := by
  have hp : ContDiffAt ℝ 1 (planeError η b (mask j.1) 1) x :=
    (planeError_analytic η b (mask j.1) 1 x).contDiffAt
  have hg : ContDiffAt ℝ 1 (guardNumerator η b (mask j.1) 1) x :=
    (contDiffAt_snd.snd.add contDiffAt_const).add (contDiffAt_fst.smul hp)
  unfold watch
  simp only [plane_gate_formula]
  by_cases h : j.2.2 = true
  · simp only [h,if_true]
    exact (contDiffAt_const.mul hg.fst).add (contDiffAt_const.mul hg.snd)
  · simp only [h,if_false]
    exact (contDiffAt_const.mul contDiffAt_snd.snd.fst).add
      (contDiffAt_const.mul contDiffAt_snd.snd.snd)

theorem watch_sign {x z : Box}
    (h : ∀ j, 0 < watch η b mask j x ↔ 0 < watch η b mask j z) (a : ι) :
    physicalGuards η b mask a x ↔ physicalGuards η b mask a z := by
  have h₀ (i : Site) (hi : H i = 0) :
      0 < g (planeH b x.2.2) i ↔ 0 < g (planeH b z.2.2) i :=
    h (a,⟨i,hi⟩,false)
  have h₁ (i : Site) (hi : H i = 0) :
      0 < g (planeH b (guardNumerator η b (mask a) 1 x)) i ↔
      0 < g (planeH b (guardNumerator η b (mask a) 1 z)) i :=
    h (a,⟨i,hi⟩,true)
  exact ⟨fun u => ⟨fun i hi => (u.1 i hi).trans (h₀ i hi),fun i hi => (h₁ i hi).mp (u.2 i hi)⟩,
    fun u => ⟨fun i hi => (u.1 i hi).trans (h₀ i hi).symm,
      fun i hi => (h₁ i hi).mpr (u.2 i hi)⟩⟩

theorem watch_lip (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (mask : ι → Choice)
    (j : Check ι) (hc : IsCompact (slab D)) (hv : Convex ℝ (slab D)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ slab D, ∀ v ∈ slab D,
      |watch η b mask j u - watch η b mask j v| ≤ K * dist u v := by
  let f := watch η b mask j
  have hd := watch_smooth η b mask j
  have hm : ContinuousOn (fderiv ℝ f) (slab D) := fun u _ =>
    ((hd u).fderiv_right (m:=0) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨K,hk⟩ := hc.exists_bound_of_continuousOn (f:=fderiv ℝ f) hm
  refine ⟨max K 0,le_max_right _ _,?_⟩
  intro u hu v hv'
  rw [←Real.norm_eq_abs, dist_eq_norm]
  exact hv.norm_image_sub_le_of_norm_fderiv_le
    (fun t _ => (hd t).differentiableAt le_rfl)
    (fun t ht => (hk t ht).trans (le_max_left _ _)) hv' hu

end MAIS.CoinLine.ParityChart

