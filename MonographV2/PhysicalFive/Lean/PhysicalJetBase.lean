import SevenCenters39
import VelocityWitness
import MixedPairJet
import SquareTrueObservables

/-! The ray in actual coordinates and the finite matrix data it needs. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four
open MF25.RayJet MF25.NILWitness Filter Topology Set
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

def inputRay (w : Cubic) (v : Transition45.Shape) :=
  signedRay ((0:ℝ),along0 w) (init4 w) v

def kick : Transition45.Shape →L[ℝ] Active :=
  targetLinear ∘L .inr ℝ (ℝ × Along) Transition45.Shape

theorem inputRay_zero (w : Cubic) (v : Transition45.Shape) : inputRay w v 0 = rootParams w :=
  signedRay_zero _ _ _

theorem inputRay_add (w : Cubic) (v : Transition45.Shape) (t : ℝ) :
    inputRay w v t = rootParams w + t • ((0,v) : Params) := by
  simp [inputRay,signedRay,rootParams]

theorem inputRay_analytic (w : Cubic) (v : Transition45.Shape) : AnalyticAt ℝ (inputRay w v) 0 := by
  have e : inputRay w v = fun t => rootParams w + t • ((0,v) : Params) :=
    funext (inputRay_add _ _)
  rw [e]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem inputRay_model {y : Center} {z : Roots} (r : AtRoot z)
    (i : Site) {v : Transition45.Shape} {t : ℝ} {u : Marks45.Chart}
    (h : Sys y (inputRay (actualW z) v t,u) = 0) :
    Marks45.model 0 u = Marks45.model 0 (sites z i) + t • kick v := by
  have ha : Marks45.model 0 u = targetLinear (inputRay (actualW z) v t) := by
    change Marks45.model (Marks45.physicalTable y.a y.b y.c 0) u -
      targetLinear (inputRay (actualW z) v t) = 0 at h
    rw [Marks45.table_zero] at h
    exact sub_eq_zero.mp h
  have hb := sites_zero y z r i
  change Marks45.model (Marks45.physicalTable y.a y.b y.c 0) (sites z i) -
      targetLinear (rootParams (actualW z)) = 0 at hb
  rw [Marks45.table_zero] at hb
  rw [ha,inputRay_add,map_add,map_smul,sub_eq_zero.mp hb]
  rfl

theorem inputRay_shape (y : Center) (w : Cubic) (v : Transition45.Shape) (t : ℝ)
    (u : Marks45.Chart) : Shp y (inputRay w v t,u) = Marks45.shape 0 u := by
  change Marks45.shape (Marks45.physicalTable y.a y.b y.c 0) u = _
  rw [Marks45.table_zero]

theorem fixed_model_analytic (u : Marks45.Chart) : AnalyticAt ℝ (Marks45.model 0) u := by
  have h := Marks45.model_smooth.contDiffAt (x := (0,u))
  have e : AnalyticAt ℝ (fun x : Marks45.Chart => ((0:Marks45.TableEntries),x)) u :=
    analyticAt_const.prod analyticAt_id
  have hh := h.analyticAt.comp_of_eq e rfl
  unfold Function.comp at hh
  exact hh

theorem fixed_shape_analytic (u : Marks45.Chart) : AnalyticAt ℝ (Marks45.shape 0) u := by
  have h := Marks45.shape_smooth.contDiffAt (x := (0,u))
  have e : AnalyticAt ℝ (fun x : Marks45.Chart => ((0:Marks45.TableEntries),x)) u :=
    analyticAt_const.prod analyticAt_id
  have hh := h.analyticAt.comp_of_eq e rfl
  unfold Function.comp at hh
  exact hh

def jetSpeed (z : Roots) (k : Site → Marks45.Chart)
    (J : Site → Active →L[ℝ] Marks45.Chart) (i : Site) :
    Transition45.Shape →L[ℝ] Transition45.Shape :=
  aug (Marks45.shape 0) (sites z i) (k i) sigmaCLM ∘L J i ∘L kick

def jetOdd (z : Roots) (k : Site → Marks45.Chart)
    (J : Site → Active →L[ℝ] Marks45.Chart) (j : Fin 3) :
    Transition45.Shape →L[ℝ] Transition45.Shape :=
  odd (Marks45.model 0) (Marks45.shape 0) (sites z (mixed j)) (k (mixed j)) sigmaCLM
     (J (mixed j)) ∘L kick

structure RayInputs (z : Roots) (k : Site → Marks45.Chart)
    (J : Site → Active →L[ℝ] Marks45.Chart) : Prop where
  zero : ∀ i, k (.inl i) = 0
  inv : ∀ i, Function.LeftInverse (J i) (aug (Marks45.model 0) (sites z i) (k i) sigmaCLM)
  tangent : ∀ j, fderiv ℝ (Marks45.model 0) (sites z (mixed j)) (k (mixed j)) = 0
  shape : ∀ j, fderiv ℝ (Marks45.shape 0) (sites z (mixed j)) (k (mixed j)) = 0
  normal : ∀ j, sigmaCLM (k (mixed j)) = 1
  product : ∀ j, piCLM (k (mixed j)) ≠ 0
  separate : Function.Injective (jetSpeed z k J)
  contact : piCLM ∘L J contactSite ∘L kick ≠ 0
  fold : ∀ j, sigmaCLM ∘L J (mixed j) ∘L kick ≠ 0
  cubic : ∀ j, jetOdd z k J j ≠ 0

def jetGood (z : Roots) (k : Site → Marks45.Chart)
    (J : Site → Active →L[ℝ] Marks45.Chart) (v : Transition45.Shape) : Prop :=
  (∀ j, jetOdd z k J j v ≠ 0) ∧
  (∀ j, sigmaCLM (J (mixed j) (kick v)) ≠ 0) ∧
  piCLM (J contactSite (kick v)) ≠ 0

#print axioms inputRay_model
#print axioms inputRay_shape
#print axioms fixed_model_analytic
#print axioms fixed_shape_analytic
end
end MF25.Crossing44.Reconstructed
