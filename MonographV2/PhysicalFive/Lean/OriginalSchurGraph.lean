import OriginalSchur
import Mathlib.Analysis.Analytic.Basic
namespace StructureCompetition.Physical45.CompensationRoots
open Filter Topology
noncomputable section
variable {L U M V : Type*}
 [NormedAddCommGroup L] [NormedSpace ℝ L] [NormedAddCommGroup U] [NormedSpace ℝ U]
 [NormedAddCommGroup M] [NormedSpace ℝ M] [NormedAddCommGroup V] [NormedSpace ℝ V]
def graphUpper (F : L×U→M×V) (g:U→L) (u:U):V := (F (g u,u)).2
/-- The eliminated equations are a genuine local graph, not only numerical
equalities at a sample. Its derivative is the full Schur complement. -/
theorem graph_schur_derivative {F : L×U→M×V} {g:U→L} {l:L} {u:U}
 (A:L≃L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V)
 (hg:HasFDerivAt g (fderiv ℝ g u) u) (he:g u=l)
 (hf:HasFDerivAt F (fullBlock A.toContinuousLinearMap B C D) (l,u))
 (hlo:∀ᶠ q in 𝓝 u,(F (g q,q)).1=(F (l,u)).1):
 HasFDerivAt (graphUpper F g) (schur A B C D) u ∧
 ∀ du:U, fderiv ℝ g u du=-(A.symm (B du)):=by
 let T := (fderiv ℝ g u).prod (ContinuousLinearMap.id ℝ U)
 have hgraph : HasFDerivAt (fun q=> (g q,q)) T u:=hg.prodMk (hasFDerivAt_id u)
 have hd : HasFDerivAt F (fullBlock A.toContinuousLinearMap B C D) (g u,u):=by rw [he];exact hf
 have hcomp:=hd.comp (f:=fun q:U=>(g q,q)) u hgraph
 have hlow:=(hcomp.fst).unique ((hasFDerivAt_const (F (l,u)).1 u).congr_of_eventuallyEq hlo)
 have hdt (du:U):fderiv ℝ g u du=-(A.symm (B du)):=by
   have e:=congrArg (fun f:U→L[ℝ]M=>f du) hlow
   change A (fderiv ℝ g u du)+B du=0 at e
   apply A.injective
   rw [map_neg,A.apply_symm_apply]
   exact eq_neg_of_add_eq_zero_left e
 refine ⟨?_,hdt⟩
 have e : ((ContinuousLinearMap.snd ℝ M V).comp
     ((fullBlock A.toContinuousLinearMap B C D).comp T)) =schur A B C D:=by
   ext du
   change C (fderiv ℝ g u du)+D du=D du-C (A.symm (B du))
   rw [hdt,map_neg]
   abel
 have hu:=hcomp.snd
 change HasFDerivAt (graphUpper F g) _ u at hu
 exact e ▸ hu
/-- Regularity in original coordinates follows from an exact lower chart and
the actual upper derivative, via the full 39-equation differential. -/
theorem graph_full_rank {F : L×U→M×V} {g:U→L} {l:L} {u:U}
 (A:L≃L[ℝ]M) (B:U→L[ℝ]M) (C:L→L[ℝ]V) (D:U→L[ℝ]V)
 (hg:HasFDerivAt g (fderiv ℝ g u) u) (he:g u=l)
 (hf:HasFDerivAt F (fullBlock A.toContinuousLinearMap B C D) (l,u))
 (hlo:∀ᶠ q in 𝓝 u,(F (g q,q)).1=(F (l,u)).1)
 (hreg:Function.Bijective (fderiv ℝ (graphUpper F g) u)):
 Function.Bijective (fderiv ℝ F (l,u)):=by
 have hS :=(graph_schur_derivative A B C D hg he hf hlo).1.fderiv
 rw [hS] at hreg
 rw [hf.fderiv]
 exact schur_full_bijective A B C D hreg
#print axioms graph_schur_derivative
#print axioms graph_full_rank
end
end StructureCompetition.Physical45.CompensationRoots
