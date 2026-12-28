import PhysicalJetBase
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A moving secant with one fixed nonzero reciprocal position.
The derivative at the moving position is the jet of the genuine mark. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 Set Filter Topology
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 7600

theorem secant_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g B : ℝ → E} {c d : E} {V : ℝ} (hv : V ≠ 0)
    (hd : HasDerivAt B d 0) (left : ∀ t, f t + t • g t = B t)
    (right : ∀ t, f t + V • g t = c) :
    HasDerivAt f (d-g 0) 0 ∧ HasDerivAt g (-V⁻¹ • (d-g 0)) 0 := by
  have eq : g =ᶠ[𝓝 (0:ℝ)] fun t => (V-t)⁻¹ • (c-B t) := by
    filter_upwards [eventually_ne_nhds hv.symm] with t ht
    rw [← right t,← left t,add_sub_add_left_eq_sub,← sub_smul,
      inv_smul_smul₀ (sub_ne_zero.mpr ht.symm)]
  have dg : DifferentiableAt ℝ g 0 := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ eq
    exact (((hasDerivAt_id' (0:ℝ)).const_sub V).inv (by simpa using hv)).differentiableAt.smul
      (hd.const_sub c).differentiableAt
  have hf : HasDerivAt f (d-g 0) 0 := by
    have he : f = B - (fun t : ℝ => t) • g := by
      funext t
      change f t = B t - t • g t
      rw [← left t,add_sub_cancel_right]
    rw [he]
    simpa only [zero_smul,one_smul,zero_add] using! hd.sub ((hasDerivAt_id' (0:ℝ)).smul dg.hasDerivAt)
  refine ⟨hf,?_⟩
  have e : g = (fun t => V⁻¹ • (c-f t)) := by
    funext t
    rw [← right t,add_sub_cancel_left,inv_smul_smul₀ hv]
  nth_rw 1 [e]
  rw [neg_smul]
  simpa only [smul_neg] using! (hf.const_sub c).const_smul V⁻¹

def kernelLeft (y V : ℝ) : Thirteen := (chart y 0 0).2.2.1 - (chart y 0 V).2.2.1

def actualKernel (y V : ℝ) : Marks45.Chart :=
  (0,kernelLeft y V,-V⁻¹ • kernelLeft y V,1,V)

theorem actualKernel_derivative (y : ℝ) {V : ℝ} (hv : V ≠ 0) :
    HasDerivAt (fun t => chart y t V) (actualKernel y V) 0 := by
  have e := secant_jet (f := fun t => (chart y t V).2.1)
      (g := fun t => (chart y t V).2.2.1) (c := mark y V) hv (mark_contact_derivative y)
      (fun t => mark_left y t V) (fun t => mark_right y t V)
  have hs := (hasDerivAt_id' (0:ℝ)).add_const V
  have hp : HasDerivAt (fun t => t*V) V 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const V
  exact (hasDerivAt_const 0 (frame y)).prodMk
    (e.1.prodMk (e.2.prodMk (hs.prodMk hp)))

theorem actualKernel_shape (y : ℝ) {V : ℝ} (hv : V ≠ 0) :
    fderiv ℝ (shape 0) (chart y 0 V) (actualKernel y V) = 0 := by
  have h := (MF25.Crossing44.Reconstructed.fixed_shape_analytic (chart y 0 V)).differentiableAt
  have e : (shape 0 ∘ (fun t => chart y t V)) =ᶠ[𝓝 (0:ℝ)] fun _ => ![-1,1,0,-1] := by
    filter_upwards [eventually_ne_nhds hv.symm] with t ht
    obtain ⟨a,b,c,d⟩ := shape_values y t V (Or.inl ht)
    rw [Function.comp_apply,nil_shape,nilValues,a,b,c,d]
  exact (h.hasFDerivAt.comp_hasDerivAt 0 (actualKernel_derivative y hv)).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq e)

#print axioms secant_jet
#print axioms actualKernel_derivative
#print axioms actualKernel_shape
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
