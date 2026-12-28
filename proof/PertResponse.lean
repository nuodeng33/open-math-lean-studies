module

public import PertNormalJet
public import PertBridge

@[expose] public section
namespace Chapter10.WeakJacobian.Paper.Pert
open Perturbed.Bridge Chapter10.SevenMarkRationalCertificate
noncomputable section
def response (t : ℝ) (x : Raw45) : ℝ :=
  actualNumerator x t - (J t / den t)*actualDelta x t
def normalLin (t : ℝ) (z : Fin 6 → ℝ) : ℝ :=
    comb t z 0 1 2 - (J t/den t)*comb t z 3 4 5
theorem response_eq (x : Raw45) (t : ℝ) :
    response t x=normalLin t (fun i => (coeffExpr i).eval x) := by
  rw [response,actualNumerator_comb,actualDelta_comb]; rfl
theorem response_diff (x : Raw45) (t : ℝ) : DifferentiableAt ℝ (response t) x := by
  have eq : response t = fun z => normalLin t (fun i => (coeffExpr i).eval z) :=
    funext (fun z => response_eq z t)
  rw [eq]
  unfold normalLin comb
  have h (i : Fin 6) := (coeffExpr i).diffAt x
  exact ((h 0).fun_add (((h 1).fun_add ((h 2).const_mul t)).const_mul t)).fun_sub
    (((h 3).fun_add (((h 4).fun_add ((h 5).const_mul t)).const_mul t)).const_mul (J t/den t))
theorem normal_direction (t : ℝ) (w : Raw45) :
    HasDerivAt (fun s : ℝ => response t (fun i => baseR i + s*w i))
      (normalLin t (fun i => (coeffExpr i).jet baseR w)) 0 := by
  have h (i : Fin 6) := (coeffExpr i).hasDerivAt_real baseR w
  simp_rw [response_eq]
  exact ((h 0).add (((h 1).add ((h 2).const_mul t)).const_mul t)).sub
    (((h 3).add (((h 4).add ((h 5).const_mul t)).const_mul t)).const_mul (J t/den t))
theorem jets_entry (i : Fin 6) (j : Fin 45) :
    (coeffExpr i).jet baseR (basisVec j) = (entry Perturbed.Tab.normalCoef i.val j.val : ℝ) := by
  have h : basisVec j = fun k : Fin 45 => (unitQ j k : ℝ) := by
    funext k;by_cases he : k=j <;> simp [basisVec,unitQ,he]
  rw [h]
  change (coeffExpr i).jet (fun k => (baseQ k : ℝ)) _ = _
  rw [Expr.jet_ratCast,coeff_jet]
#print axioms normal_direction
#print axioms jets_entry
end
end Chapter10.WeakJacobian.Paper.Pert
