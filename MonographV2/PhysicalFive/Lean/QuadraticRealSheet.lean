import QuadraticFive
import SymmetricAxes
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots.TwoRoot
open Filter Topology
noncomputable section
def eng (L:Q→Fin 5→Q) (V:Fin 9→ℝ) (i:Fin 9) (p:Q) :=
 V i+∑ j,(hCon i j*(L p j).1+gCon i j*(L p j).2)
theorem physical_real_sheet {y:ℝ} (hy:Phi y=0) (α l e:ℝ) :
 ∃ Y Z:ℝ→ℝ, ∃ L:Q→Fin 5→Q,
 Y 0=y ∧ Z 0=zeroArm y ∧ AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ Z 0 ∧
 (∀ᶠ t in 𝓝 (0:ℝ),reciprocalRows t (Y t) (Z t)=(0,0)) ∧
 (∀j,AnalyticAt ℝ (fun p=>L p j) (0,0)) ∧
 (∀ V i,AnalyticAt ℝ (eng L V i) (0,0)) ∧
 ∀ᶠ xy in 𝓝 ((0,0):Q),xy.1≠xy.2 →∀ V i,
 eng L V i (xy.1+xy.2,xy.1*xy.2)=pairSection V (fun t=>upperFive α l e t (Y t) (Z t)) xy.1 xy.2 i := by
 obtain ⟨u,L,ua,ust,la,_,roots⟩:=physical_five_symmetric hy α l e
 obtain ⟨Y,Z,hy0,hz0,ay,az,_,g,unique⟩:=true_lower_germ hy
 let cp:Q×ℝ:=((0,0),0)
 have cu : ContinuousAt (fun s:Q×ℝ=>u s.1) cp := ua.continuousAt.comp (f:=@Prod.fst Q ℝ) (x:=cp) continuousAt_fst
 have yc : ContinuousAt (fun s:Q×ℝ=>evalRoot s.2 (u s.1)) cp := by
   unfold evalRoot;exact (continuousAt_fst.comp cu).add (continuousAt_snd.mul (continuousAt_snd.comp cu))
 have pp := (continuousAt_snd.prodMk yc).tendsto
 have cc : (cp.2,evalRoot cp.2 (u cp.1))=((0:ℝ),y) := by dsimp [cp,evalRoot];simp [ust]
 rw [cc] at pp
 have joint : ∀ᶠ pt in 𝓝 cp, pt.2^2=pt.1.1*pt.2-pt.1.2 →
  ∀j,evalRoot pt.2 (L pt.1 j)=upperFive α l e pt.2 (Y pt.2) (Z pt.2) j := by
   filter_upwards [roots,pp.eventually unique] with pt h hu ht
   obtain ⟨rows,eq⟩:=h ht
   obtain ⟨ey,ez⟩:=hu _ rows
   intro j;rw [ey,ez];exact eq j
 refine ⟨Y,Z,L,hy0,hz0,ay,az,g,la,?_,?_⟩
 · intro V i;unfold eng;apply analyticAt_const.add
   apply Finset.analyticAt_fun_sum;intro j _
   exact (analyticAt_const.mul (analyticAt_fst.comp (la j))).add (analyticAt_const.mul (analyticAt_snd.comp (la j)))
 · let s:=fun xy:Q=>(xy.1+xy.2,xy.1*xy.2)
   have cx : ContinuousAt (fun p:Q=>(s p,p.1)) (0,0) := by unfold s;fun_prop
   have cy : ContinuousAt (fun p:Q=>(s p,p.2)) (0,0) := by unfold s;fun_prop
   have ex : (s (0,0),(0:ℝ))=cp:=by simp [s,cp]
   have a:=cx.tendsto;have b:=cy.tendsto
   change Tendsto _ _ (𝓝 (s (0,0),(0:ℝ))) at a b
   rw [ex] at a b
   filter_upwards [a.eventually joint,b.eventually joint] with xy h1 h2 h V i
   specialize h1 (by change xy.1^2=(xy.1+xy.2)*xy.1-xy.1*xy.2;ring)
   specialize h2 (by change xy.2^2=(xy.1+xy.2)*xy.2-xy.1*xy.2;ring)
   unfold eng pairSection
   congr 1;apply Finset.sum_congr rfl;intro j _
   let P:Q:=L (s xy) j
   have e1:evalRoot xy.1 P=upperFive α l e xy.1 (Y xy.1) (Z xy.1) j:=h1 j
   have e2:evalRoot xy.2 P=upperFive α l e xy.2 (Y xy.2) (Z xy.2) j:=h2 j
   dsimp only;rw [←e1,←e2]
   have sec:secantSlope xy.1 xy.2 (evalRoot xy.1 P) (evalRoot xy.2 P)=P.2:=by
    unfold secantSlope;apply (div_eq_iff (sub_ne_zero.mpr h)).mpr;unfold evalRoot;ring
   rw [sec]
   change hCon i j*P.1+gCon i j*P.2=hCon i j*(P.1+xy.1*P.2-xy.1*P.2)+gCon i j*P.2
   ring
#print axioms physical_real_sheet
end
end StructureCompetition.Physical45.CompensationRoots.TwoRoot
