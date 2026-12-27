import QuadraticUpper
import UpperFive
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots.TwoRoot
open Topology Filter
noncomputable section
def posQ (α l e:ℝ) (x:Q) (j:Fin 4):Q:=
 let a:=upperPositive α l e 0 0 0 j
 let b:=upperPositive α l e 1 0 0 j-a
 let c:=upperPositive α l e 0 1 0 j-a
 (a+(-1-x.1)*c,b-x.2*c)
theorem real_posQ (α l e v z:ℝ) (x:Q) (j:Fin 4):
 evalRoot v (posQ α l e x j)=upperPositive α l e v (-1-evalRoot v x) z j := by
 rw [upper_affine];unfold posQ evalRoot;dsimp only;ring
theorem physical_five_symmetric {y:ℝ} (hy:Phi y=0) (α l e:ℝ):
 ∃ u:Q→Q,∃ L:Q→Fin 5→Q,AnalyticAt ℝ u (0,0) ∧ (u (0,0)).1=y ∧
 (∀j,AnalyticAt ℝ (fun p=>L p j) (0,0)) ∧
 (∀ᶠ p in 𝓝 ((0,0):Q),physical.lift p (u p)=(0,0)) ∧
 ∀ᶠ pt in 𝓝 (((0,0):Q),(0:ℝ)),pt.2^2=pt.1.1*pt.2-pt.1.2 →
 let Y:=evalRoot pt.2 (u pt.1)
 let Z:=upperArm pt.2 Y
 reciprocalRows pt.2 Y Z=(0,0) ∧ ∀j,evalRoot pt.2 (L pt.1 j)=upperFive α l e pt.2 Y Z j := by
 obtain ⟨u,ua,ust,uh,hr⟩:=physical_quadratic_branch hy
 let C:=quotLift (numForm α l e) wholeForm u
 obtain ⟨ca,croot⟩:=quotient_analytic (numForm α l e) wholeForm ua (whole0 _)
 let L:Q→Fin 5→Q:=fun p:Q=>Fin.cases (C p) (fun j:Fin 4=>posQ α l e (u p) j)
 refine ⟨u,L,ua,ust,?_,uh,?_⟩
 · intro j;refine Fin.cases ?_ (fun k=>?_) j
   · exact ca
   · change AnalyticAt ℝ (fun p:Q=>posQ α l e (u p) k) (0,0)
     have u1:=analyticAt_fst.comp ua
     have u2:=analyticAt_snd.comp ua
     unfold posQ;fun_prop
 · have ec:=(continuousAt_fst (p:=(((0,0):Q),(0:ℝ)))).tendsto.eventually croot
   filter_upwards [ec,hr] with pt eq h ht
   let v:=pt.2
   let Y:=evalRoot v (u pt.1)
   let Z:=upperArm v Y
   obtain ⟨dn,ce⟩:=eq v ht
   have hw : upperWhole v Y≠0:=by simpa only [evalWhole] using dn
   have hD : 1-4*v*(-1-Y)≠0:=(mul_ne_zero_iff.mp hw).1
   have hd : upperDen v Y≠0:=by intro hz;apply hw;unfold upperWhole;rw [hz];ring
   refine ⟨h ht,fun j=>?_⟩
   refine Fin.cases ?_ (fun k=>?_) j
   · change evalRoot v (C pt.1)=upperConstant α l e v Y Z
     rw [show evalRoot v (C pt.1)=upperNumerator α l e v Y/upperWhole v Y by simpa only [C,evalNumerator,evalWhole] using ce]
     apply (div_eq_iff hw).mpr
     change upperNumerator α l e v Y=upperAlong α l e (v,Y)*upperWhole v Y
     rw [mul_comm];exact (upper_cleared α l e v Y hd hD).symm
   · exact real_posQ α l e v Z (u pt.1) k
#print axioms physical_five_symmetric
end
end StructureCompetition.Physical45.CompensationRoots.TwoRoot
