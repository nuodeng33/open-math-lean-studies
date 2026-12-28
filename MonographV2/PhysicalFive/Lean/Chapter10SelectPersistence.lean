import Chapter10SelectWall
import Chapter10SelectMoving

/-! Continuation of selected centers on their original wall functions. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology Transition45 BoxCheck.Four
open Selection (Triple assign mask)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable (z : Roots) (r : AtRoot z)

def adjusted (d : Triple) : Params := place0 (nil (cubicTarget (current z r d) z.x0))

theorem contact_solution :
    ∀ᶠ d in 𝓝 (0:Triple),
      model 0 (chart (current z r d) z.x0 0 0) = nil (cubicTarget (current z r d) z.x0) := by
  filter_upwards [current_ok z r] with d hd
  have f := Selection.assign_fits r.hy r.hp (finitePos z) d
  rw [← hd] at f
  have h : Retained (current z r d) z.x0 0 := by
    exact ⟨Or.inl rfl, by simpa using f.value 0 (Or.inl rfl)⟩
  exact physical_39 _ f.slope r.hy r.hp h h (Or.inr ⟨rfl,rfl⟩)

theorem adjusted_near :
    Tendsto (adjusted z r) (𝓝 0) (𝓝 (rootParams (SevenActual.cubicTarget z.x0))) := by
  have hm : Continuous (model 0) := by
    have g : Continuous (fun a : Marks45.Chart => ((0:TableEntries),a)) :=
      continuous_const.prodMk continuous_id
    have f : Continuous (fun a : TableEntries × Marks45.Chart => model a.1 a.2) :=
      model_smooth.continuous
    have h := f.comp g
    exact h
  have hc := (chart_near z r 0 0 (Or.inr ⟨rfl,rfl⟩))
  have ht := ((place0_diff.continuous.comp hm).tendsto _).comp hc
  have eq := (contact_solution z r).self_of_nhds
  rw [current_chart,current_target] at eq
  change Tendsto _ _ (𝓝 (place0 (model 0 (SevenActual.chart z.x0 0 0)))) at ht
  rw [eq,place0_nil] at ht
  exact ht.congr' ((contact_solution z r).mono fun _ h => congrArg place0 h)

variable {y : Center} {W : Params → Transition45.Shape} {b : ∀ i, Tag i → Params → Marks45.Chart}
    {x : Site → Marks45.Chart}

theorem contact_wall
    (data : SevenData (Sys y) validChart (discMap sigmaCLM piCLM)
      (rootParams (SevenActual.cubicTarget z.x0)) x W b)
    (hx : x contactSite = SevenActual.chart z.x0 0 0) :
    ∀ᶠ d in 𝓝 (0:Triple), W (adjusted z r d) 0 = 0 := by
  have h := (data.regular (.inr ())).2.unique
  change ∀ᶠ p in 𝓝 (_, x contactSite), Sys y p = 0 → b contactSite () p.1 = p.2 at h
  rw [hx] at h
  have paired := (adjusted_near z r).prodMk_nhds (chart_near z r 0 0 (Or.inr ⟨rfl,rfl⟩))
  filter_upwards [paired.eventually h, contact_solution z r] with d h₁ h₂
  have eq : b contactSite () (adjusted z r d) = chart (current z r d) z.x0 0 0 :=
    h₁ ((at_zero y _ _).mpr h₂)
  have e := congrFun data.disc (adjusted z r d)
  change W _ 0 = discMap _ _ (_,b contactSite () (adjusted z r d)) at e
  rw [e,eq]
  change ((0:ℝ)+0)^2-4*(0*0) = 0
  norm_num

theorem mixed_wall
    (data : SevenData (Sys y) validChart (discMap sigmaCLM piCLM)
      (rootParams (SevenActual.cubicTarget z.x0)) x W b)
    (i : Fin 3) (hx : x (mixed i) = SevenActual.chart z.x0 0 (finitePos z i))
    (I : Finset (Fin 3)) (hi : i ∈ I) :
    ∀ᶠ t in 𝓝 (0:ℝ), t ≠ 0 → W (adjusted z r (mask I t)) i.succ = 0 := by
  have h := sheet_wall (data.folds i)
  rw [hx] at h
  have hn := (Selection.roots_positions z r).nz i
  have paired := (adjusted_near z r).prodMk_nhds
    (chart_near z r 0 (finitePos z i) (Or.inl hn.symm))
  have h0 : mask I 0 = 0 := by funext j; simp [mask]
  have hm : Tendsto (mask I) (𝓝 0) (𝓝 0) := by
    simpa only [h0] using ((Selection.mask_continuous I).continuousAt (x:=0)).tendsto
  filter_upwards [hm.eventually (paired.eventually h), hm.eventually (current_ok z r)]
    with t ht he
  intro tn
  have a := selected_kernel _ z r I tn he i hi
  exact ht ((at_zero y _ _).mpr a.1) ⟨_,rfl⟩ a.2.2.2

theorem retained_walls
    (data : SevenData (Sys y) validChart (discMap sigmaCLM piCLM)
      (rootParams (SevenActual.cubicTarget z.x0)) x W b)
    (hc : x contactSite = SevenActual.chart z.x0 0 0)
    (hf : ∀ i, x (mixed i) = SevenActual.chart z.x0 0 (finitePos z i))
    (I : Finset (Fin 3)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), W (adjusted z r (mask I t)) 0 = 0 ∧
      ∀ i ∈ I, W (adjusted z r (mask I t)) i.succ = 0 := by
  have h0 : mask I 0 = 0 := by funext j; simp [mask]
  have hm : Tendsto (mask I) (𝓝 0) (𝓝 0) := by
    simpa only [h0] using ((Selection.mask_continuous I).continuousAt (x:=0)).tendsto
  have h := hm.eventually (contact_wall z r data hc)
  have e : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i : ↥I, t ≠ 0 →
      W (adjusted z r (mask I t)) i.val.succ = 0 :=
    eventually_all.mpr fun i => mixed_wall z r data i.val (hf i.val) I i.property
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  filter_upwards [pos, h.filter_mono nhdsWithin_le_nhds,
    e.filter_mono nhdsWithin_le_nhds] with t ht hh ee
  exact ⟨hh,fun i hi => ee ⟨i,hi⟩ ht.ne'⟩

#print axioms adjusted_near
#print axioms retained_walls
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
