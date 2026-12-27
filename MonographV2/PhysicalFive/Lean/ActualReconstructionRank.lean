import StructureCompetition.Marks45.LocalDifferential
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

namespace StructureCompetition.Physical45.CompensationRoots
open Filter Topology
noncomputable section

variable {Z L P U : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
 [NormedAddCommGroup L] [NormedSpace ℝ L]
 [NormedAddCommGroup P] [NormedSpace ℝ P]
 [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A genuine differentiable reconstruction from lower output and retained
parameters suffices; there is no need to identify every entry of the original
39-by-39 matrix. The upper output is the actual reduced equation on this
local graph, not merely a numerical equality at its center. -/
theorem reconstruction_injective {F : Z → L × U} {p : Z → P}
 {rec : L × P → Z} {upper : L × P → U} {z : Z}
 (df : DifferentiableAt ℝ F z) (dp : DifferentiableAt ℝ p z)
 (dr : DifferentiableAt ℝ rec ((F z).1,p z))
 (du : DifferentiableAt ℝ upper ((F z).1,p z))
 (hr : (fun x => rec ((F x).1,p x)) =ᶠ[𝓝 z] id)
 (hu : (fun x => (F x).2) =ᶠ[𝓝 z] (fun x => upper ((F x).1,p x)))
 (hupper : Function.Injective (fun v : P => fderiv ℝ upper ((F z).1,p z) (0,v))) :
 Function.Injective (fderiv ℝ F z) := by
 let A := ((ContinuousLinearMap.fst ℝ L U).comp (fderiv ℝ F z)).prod (fderiv ℝ p z)
 have da : HasFDerivAt (fun x => ((F x).1,p x)) A z :=
   df.hasFDerivAt.fst.prodMk dp.hasFDerivAt
 have drc := dr.hasFDerivAt.comp z da
 have e1 := drc.unique ((hasFDerivAt_id z).congr_of_eventuallyEq hr)
 have duc := du.hasFDerivAt.comp z da
 have e2 := df.hasFDerivAt.snd.unique (duc.congr_of_eventuallyEq hu)
 intro a b h
 have hh : (fderiv ℝ F z a).1 = (fderiv ℝ F z b).1 := congrArg Prod.fst h
 have hh2 : (fderiv ℝ F z a).2 = (fderiv ℝ F z b).2 := congrArg Prod.snd h
 have ea := congrArg (fun m : Z →L[ℝ] U => m a) e2
 have eb := congrArg (fun m : Z →L[ℝ] U => m b) e2
 change (fderiv ℝ F z a).2 = fderiv ℝ upper ((F z).1,p z) (A a) at ea
 change (fderiv ℝ F z b).2 = fderiv ℝ upper ((F z).1,p z) (A b) at eb
 have ep : fderiv ℝ p z a = fderiv ℝ p z b := by
   apply hupper
   have e := ea.symm.trans (hh2.trans eb)
   change fderiv ℝ upper ((F z).1,p z) ((fderiv ℝ F z a).1,fderiv ℝ p z a) =
     fderiv ℝ upper ((F z).1,p z) ((fderiv ℝ F z b).1,fderiv ℝ p z b) at e
   rw [hh] at e
   have ea' : ((fderiv ℝ F z b).1,fderiv ℝ p z a) =
       ((fderiv ℝ F z b).1,0)+(0,fderiv ℝ p z a) := by simp
   have eb' : ((fderiv ℝ F z b).1,fderiv ℝ p z b) =
       ((fderiv ℝ F z b).1,0)+(0,fderiv ℝ p z b) := by simp
   rw [ea',eb',map_add,map_add] at e
   exact add_left_cancel e
 have ec : A a = A b := Prod.ext hh ep
 have ra := congrArg (fun m : Z →L[ℝ] Z => m a) e1
 have rb := congrArg (fun m : Z →L[ℝ] Z => m b) e1
 change fderiv ℝ rec ((F z).1,p z) (A a) = a at ra
 change fderiv ℝ rec ((F z).1,p z) (A b) = b at rb
 exact ra.symm.trans ((congrArg _ ec).trans rb)

#print axioms reconstruction_injective
end
end StructureCompetition.Physical45.CompensationRoots
