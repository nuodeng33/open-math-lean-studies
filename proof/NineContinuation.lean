module
public import NineRegular
public import NineRecover
public import StructureCompetition.Transition45.Implicit

/-! A common analytic continuation in the scale and all 31 centered labels. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

open Filter Topology
open StructureCompetition.Transition45

abbrev Space := ℝ × Vec
def origin : Space := (0,label)
def equation (p : Space × Vec) : Vec := joint (p.1.1,p.2) - p.1.2

theorem analytic_eq (p : Space × Vec) : AnalyticAt ℝ equation p :=
  ((joint_analytic _).comp ((analyticAt_fst.comp analyticAt_fst).prod
    analyticAt_snd)).sub (analyticAt_snd.comp analyticAt_fst)

lemma slice_derivative (p : Space) (x : Vec) :
    fderiv ℝ equation (p,x) ∘L ContinuousLinearMap.inr ℝ Space Vec =
      fderiv ℝ (family p.1) x := by
  have h : HasFDerivAt (fun q : Vec => (p,q)) (ContinuousLinearMap.inr ℝ Space Vec) x :=
    (hasFDerivAt_const p x (𝕜 := ℝ)).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)
  have u := (analytic_eq (p,x)).differentiableAt.hasFDerivAt.comp x h
  have w : HasFDerivAt (family p.1)
      (fderiv ℝ equation (p,x) ∘L ContinuousLinearMap.inr ℝ Space Vec) x := by
    have v := u.add (hasFDerivAt_const p.2 x (𝕜 := ℝ))
    simpa [Function.comp_def,equation,joint] using v
  exact w.fderiv.symm

def RegularRoot (x : Vec) := initial x = label ∧ delta x ≠ 0 ∧ (fderiv ℝ initial x).IsInvertible

lemma continuous_delta : Continuous delta := by
  unfold delta
  fun_prop

def Accept (p : Space) (x : Vec) : Prop :=
  family p.1 x = p.2 ∧ delta x ≠ 0 ∧ (fderiv ℝ (family p.1) x).IsInvertible ∧
  (p.1 ≠ 0 → readBack (realize (input p.1 x)) = input p.1 x ∧
    raw (realize (input p.1 x)) = curve p.1 p.2)

theorem continue_point (x : Vec) (a : RegularRoot x) :
    ∃ u : Space → Vec, AnalyticAt ℝ u origin ∧ u origin = x ∧
      ∀ᶠ p in 𝓝 origin, Accept p (u p) := by
  have an := analytic_eq (origin,x)
  have inc : Regular equation (origin,x) := by
    unfold Regular
    rw [slice_derivative,show origin.1 = 0 from rfl,family_zero]
    exact a.2.2
  have atzero : equation (origin,x) = 0 := by
    change family 0 x - label = 0
    rw [family_zero,a.1,sub_self]
  obtain ⟨u,ha,hb⟩ := analytic_branch an inc atzero
  refine ⟨u,ha,hb.start,?_⟩
  have tend : Tendsto u (𝓝 origin) (𝓝 x) := by rw [←hb.start]; exact hb.cont
  have tg : Tendsto (fun q => (q,u q)) (𝓝 origin) (𝓝 (origin,x)) := tendsto_id.prodMk_nhds tend
  have hn := (continuous_delta.continuousAt.tendsto.comp tend).eventually (eventually_ne_nhds a.2.1)
  filter_upwards [hb.solves,tg.eventually (inc.near an),hn] with p hp hyd hnz
  have sol : family p.1 (u p) = p.2 := sub_eq_zero.mp hp
  unfold Regular at hyd
  rw [slice_derivative] at hyd
  exact ⟨sol,hnz,hyd,fun h => scaled_program h hnz sol⟩

#print axioms analytic_eq
#print axioms slice_derivative
#print axioms continue_point
end
end MultiplicationBudget.Nine
