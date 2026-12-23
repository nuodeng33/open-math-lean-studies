module

public import StructureCompetition.Physical45.RadialMap

/-! Ten regular programs at exactly the central shape. The linear solves are in the actual 39 rows. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial
open Set Filter Topology Transition45
noncomputable section

structure Centre (w : Cubic) (x : Fin 10 → Normal) : Prop where
  top : w 9 = 4
  pure : ∀ i, (x i).1 = centralShape
  roots : ∀ i, slice (x i) = nil w
  positive : ∀ i, 0 < (x i).2.1
  legal : ∀ i, Marks45.Strict (chart (x i))
  regular : ∀ i, Marks45.Regular slice (x i)
  complete : ∀ q : Normal, q.1 = centralShape → 0 < q.2.1 → slice q = nil w → ∃ i, x i = q

structure Motion (x : Fin 10 → Normal) (d : Cubic) (v : Fin 10 → Normal) : Prop where
  last : d 9 = 0
  equation : ∀ i, fderiv ℝ slice (x i) (v i) = nil d
  positive : ∀ i, 0 < ‖(v i).1‖
  ordered : StrictMono fun i => ‖(v i).1‖

variable {w d : Cubic} {a v : Normal} {s : ℝ → Normal}

lemma speed (reg : Marks45.Regular slice a) (eq : fderiv ℝ slice a v = nil d)
    (an : AnalyticAt ℝ s 0) (b : Branch (system d) (nil w) 0 a s) :
    HasDerivAt (fun t => (s t).1) v.1 0 := by
  obtain ⟨L,hL⟩ := reg
  have hs := an.differentiableAt.hasDerivAt
  have hL' : HasFDerivAt slice L.toContinuousLinearMap (s 0) := b.start.symm ▸ hL
  have ht : HasDerivAt (slice ∘ s) (nil d) 0 := by
    have hu : HasDerivAt (fun t : ℝ => nil w + t • nil d) (nil d) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (nil d)).const_add (nil w)
    refine hu.congr_of_eventuallyEq ?_
    exact b.solves.mono fun t h => sub_eq_iff_eq_add.mp h
  have he := (hL'.comp_hasDerivAt (0:ℝ) hs).unique ht
  rw [hL.fderiv] at eq
  have sol : deriv s 0 = v := L.injective (he.trans eq.symm)
  rw [sol] at hs
  exact (ContinuousLinearMap.fst ℝ Shape (ℝ × Rest)).hasFDerivAt.comp_hasDerivAt 0 hs

theorem branches {x u : Fin 10 → Normal} (hc : Centre w x) (hm : Motion x d u) :
    ∃ s : Fin 10 → ℝ → Normal, ∀ i,
      Branch (system d) (nil w) 0 (x i) (s i) ∧
      HasDerivAt (fun t => (s i t).1) (u i).1 0 := by
  have sol (i : Fin 10) : system d (0,x i) = nil w := by
    simp only [system,zero_smul,sub_zero,hc.roots]
  choose s an branch using fun i => analytic_branch (system_smooth d).contDiffAt.analyticAt
    (regular_system (hc.regular i)) (sol i)
  exact ⟨s,fun i => ⟨branch i,speed (hc.regular i) (hm.equation i) (an i) (branch i)⟩⟩

end
end StructureCompetition.Physical45.Radial
