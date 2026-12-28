import Chapter10SelectCritical
import Chapter10SelectLift

/-! The retained mixed centers are singular at every adjusted target.
The kernel direction has unit speed in the actual sum coordinate. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual BoxCheck.Four
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2200000

private theorem update_diff {f : ℝ → Thirteen} (h : DifferentiableAt ℝ f 0) (c : ℝ) :
    DifferentiableAt ℝ (fun t => Function.update (f t) 0 c) 0 := by
  rw [differentiableAt_pi]
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [Function.update_self]
    exact differentiableAt_const _
  simp only [Function.update_of_ne hi]
  exact differentiableAt_pi.mp h i

variable (u : Config)

theorem chart_direction (y : ℝ) {w : ℝ} (hw : w ≠ 0) :
    ∃ d : Marks45.Chart, d.2.2.2.1 = 1 ∧
      HasDerivAt (fun v => chart u y v w) d 0 := by
  have h := mark_diff u y
  have a : DifferentiableAt ℝ (fun v => markSlope u y v w) 0 := by
    have b : DifferentiableAt ℝ (fun v => (w-v)⁻¹ • (mark u y w - mark u y v)) 0 := by
      have c : DifferentiableAt ℝ (fun v : ℝ => (w-v)⁻¹) 0 :=
        (differentiableAt_id.const_sub w).inv (by simpa using hw)
      exact c.smul (h.const_sub _)
    apply b.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds hw.symm] with v hv
    exact ite_eq_right hv
  have b := update_diff (h.sub (differentiableAt_id.smul a)) (-1-y)
  have c := update_diff a (tangentSlope y)
  have di := hasDerivAt_id' (0:ℝ)
  have de := (di.add_const w).prodMk (di.mul_const w)
  have d := (hasDerivAt_const (0:ℝ) (frame u)).prodMk
    (b.hasDerivAt.prodMk (c.hasDerivAt.prodMk de))
  exact ⟨_,rfl,d⟩

theorem physical_kernel {y w : ℝ} (s : HasDerivAt (u.p.curve y) u.p.s 0)
    (hy : y ∈ Ioo lo hi) (hp : Phi y = 0) (h₀ : Retained u y 0)
    (hw : Retained u y w) (hn : w ≠ 0) :
    ∃ d : Marks45.Chart, d.2.2.2.1 = 1 ∧
      fderiv ℝ (model 0) (chart u y 0 w) d = 0 := by
  obtain ⟨d,hd,jet⟩ := chart_direction u y hn
  let z := chart u y 0 w
  have hm := (model_smooth.differentiable (by simp) (0,z)).hasFDerivAt
  have ht := hm.comp z ((hasFDerivAt_const (𝕜:=ℝ) (0:TableEntries) z).prodMk
    (hasFDerivAt_id (𝕜:=ℝ) z))
  have hf : DifferentiableAt ℝ (model 0) z := ht.differentiableAt
  have map := hf.hasFDerivAt.comp_hasDerivAt (0:ℝ) jet
  exact ⟨d,hd,map.unique (output_stationary u s hy hp h₀ hw hn)⟩

open Selection in
theorem selected_kernel (z : Roots) (r : AtRoot z) (I : Finset (Fin 3))
    {t : ℝ} (ht : t ≠ 0) (eq : u.p = assign z.x0 (finitePos z) (mask I t))
    (i : Fin 3) (hi : i ∈ I) :
    let a := chart u z.x0 0 (finitePos z i)
    model 0 a = nil (cubicTarget u z.x0) ∧ Strict a ∧
      (∃ d : Marks45.Chart, d.2.2.2.1 = 1 ∧ fderiv ℝ (model 0) a d = 0) ∧
      ¬ Function.Injective (fderiv ℝ (model 0) a) := by
  have hv : membership z I 0 := Or.inl rfl
  have hw : membership z I (finitePos z i) := Or.inr ⟨i,hi,rfl⟩
  have hn := (roots_positions z r).nz i
  have h := selected_39 u z r I ht eq hv hw (Or.inl hn.symm)
  have k := assign_fits r.hy r.hp (finitePos z) (mask I t)
  rw [← eq] at k
  have m := physical_kernel u k.slope r.hy r.hp
    ((selected_iff u z r I ht eq _).mpr hv) ((selected_iff u z r I ht eq _).mpr hw) hn
  refine ⟨h.1,h.2.2.mpr hn.symm,m,?_⟩
  intro inj
  obtain ⟨d,hd,hm⟩ := m
  have e : d = 0 := inj (hm.trans (map_zero _).symm)
  rw [e] at hd
  exact zero_ne_one hd

#print axioms physical_kernel
#print axioms selected_kernel
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
