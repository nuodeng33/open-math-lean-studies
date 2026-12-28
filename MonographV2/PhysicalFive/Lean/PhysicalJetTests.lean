import PhysicalJetFinal
import FoldAugmented

/-! The derivative and fold hypotheses for the four walls are consequences
of the corrected matrices and one rank test in the four selected columns. -/
namespace MF25.Crossing44.Reconstructed
open StructureCompetition Physical45 Physical45.CompensationRoots Transition45
open Physical45.CompensationRoots.BoxCheck.Four
open MF25.RayJet MF25.NILWitness Filter Topology Set
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 1000000
variable {z : Roots} {k : Site → Marks45.Chart} {J : Site → Active →L[ℝ] Marks45.Chart}
    {y : Center} {L : Fin 3 → Active →L[ℝ] ℝ} {W S : Params → Transition45.Shape}
    {b : Family Marks45.Chart} {u : Site → Set Marks45.Chart} {ρ : ℝ}
    {σ : Signs} {v : Transition45.Shape}

theorem jet_dim : Module.finrank ℝ Active = 39 := by
  simp [Active]

def jetNormals (J : Site → Active →L[ℝ] Marks45.Chart) (j : Fin 3) : Active →L[ℝ] ℝ :=
  sigmaCLM ∘L J (mixed j)

def JetRank (J : Site → Active →L[ℝ] Marks45.Chart) : Prop :=
  ∀ v : Transition45.Shape, piCLM (J contactSite (kick v)) = 0 →
    (∀ j, sigmaCLM (J (mixed j) (kick v)) = 0) → v = 0

theorem MatrixInputs.regular_inverse (a : MatrixInputs z J) (i : Fin 3 ⊕ Unit) :
    Function.LeftInverse (J (.inl i)) (fderiv ℝ (Marks45.model 0) (sites z (.inl i))) := by
  have h := a.inv (.inl i)
  rw [jetKernel,aug_at_zero] at h
  exact h

theorem MatrixInputs.regular (a : MatrixInputs z J) (i : Fin 3 ⊕ Unit) :
    Marks45.Regular (Marks45.model 0) (sites z (.inl i)) := by
  obtain ⟨e,he,_⟩ := inverse_equiv (Marks45.chart_dimension.trans jet_dim.symm)
    (a.regular_inverse i)
  refine ⟨e,?_⟩
  rw [he]
  exact (fixed_model_analytic _).differentiableAt.hasFDerivAt

theorem MatrixInputs.fold_test (a : MatrixInputs z J) (r : AtRoot z) (y : Center)
    (j : Fin 3) :
    MixedTest (Sys y) (rootParams (actualW z)) (sites z (mixed j))
      (Normals y (actualW z) (sites z) (jetNormals J) j.succ) := by
  have ha : AnalyticAt ℝ (Sys y) (rootParams (actualW z),sites z (mixed j)) :=
    transition_model_analytic _ _ _ _
  have fiber (t : Marks45.Chart) : Sys y (rootParams (actualW z),t) =
      Marks45.model 0 t - transitionTarget (rootParams (actualW z)) := by
    change Marks45.model (Marks45.physicalTable y.a y.b y.c 0) t - _ = _
    rw [Marks45.table_zero]
  have df (u : Marks45.Chart) :
      fderiv ℝ (Sys y) (rootParams (actualW z),sites z (mixed j)) (0,u) =
        fderiv ℝ (Marks45.model 0) (sites z (mixed j)) u := by
    unfold Sys rootParams
    rw [transition_derivative,←targetLinear_eq,map_zero,sub_zero]
  have h := mixed_kernel r j
  exact mixed_of_aug Marks45.chart_dimension jet_dim (fixed_model_analytic _) ha
    (sites_zero y z r _) fiber df h.2.2.1 h.1 (a.inv (mixed j))

theorem MatrixInputs.contact_row (a : MatrixInputs z J) (y : Center) (v : Transition45.Shape) :
    Normals y (actualW z) (sites z) (jetNormals J) 0 (0,v) = piCLM (J contactSite (kick v)) := by
  let p := rootParams (actualW z)
  let u := sites z contactSite
  have reg : Transition45.Regular (Sys y) (p,u) :=
    (nil_regular_iff _ _ _ _ _ _).mpr (a.regular (.inr ()))
  have inv := a.regular_inverse (.inr ())
  have hd : fderiv ℝ (Marks45.model 0) u (J contactSite (kick v)) = kick v := by
    obtain ⟨e,he,hJ⟩ := inverse_equiv (Marks45.chart_dimension.trans jet_dim.symm) inv
    generalize kick v = t
    exact (congrArg (fun m : Marks45.Chart →L[ℝ] Active =>
      m (J contactSite t)) he.symm).trans
        ((congrArg e (hJ t).symm).trans (e.apply_symm_apply _))
  change piCLM (motion (Sys y) p u (0,v)) = _
  congr 1
  apply (ContinuousLinearMap.IsInvertible.inverse_apply_eq reg).mpr
  change -fderiv ℝ (Sys y) (p,u) ((0,v),0) =
    fderiv ℝ (Sys y) (p,u) (0,J contactSite (kick v))
  dsimp only [Sys,p,rootParams]
  rw [transition_derivative,transition_derivative,hd,←targetLinear_eq,←targetLinear_eq,map_zero,
    map_zero,sub_zero,zero_sub,neg_neg]
  rfl

theorem MatrixInputs.differentials (a : MatrixInputs z J) (r : AtRoot z) (y : Center)
    (rank : JetRank J) : DifferentialInputs y z (jetNormals J) := by
  refine ⟨a.regular,a.fold_test r y,fun v hv => rank v ?_ (fun j => ?_)⟩
  · exact (a.contact_row y v).symm.trans (hv 0)
  have h := hv j.succ
  change sigmaCLM (J (mixed j)
    (fderiv ℝ (Sys y) (rootParams (actualW z),sites z (mixed j)) ((0,v),0))) = 0 at h
  unfold Sys rootParams at h
  rw [transition_derivative,map_zero,zero_sub,map_neg,map_neg,neg_eq_zero] at h
  exact h

#print axioms MatrixInputs.regular
#print axioms MatrixInputs.fold_test
#print axioms MatrixInputs.contact_row
#print axioms MatrixInputs.differentials
end
end MF25.Crossing44.Reconstructed
