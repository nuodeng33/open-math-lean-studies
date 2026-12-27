import QuadraticRealSheet
set_option autoImplicit false
namespace StructureCompetition.Physical45.CompensationRoots.TwoRoot
open Set Filter Topology
noncomputable section
theorem slope_arc (F C h:ℝ→ℝ) (a:ℝ) (aF:AnalyticAt ℝ F 0) (cC:ContinuousAt C 0)
 (h0:h 0=0) (ch:ContinuousAt h 0) (hn:∀ᶠ t in 𝓝[≠](0:ℝ),h t≠0)
 (he:∀ᶠ t in 𝓝[≠](0:ℝ),F (h t)=a+h t*C t) : F 0=a ∧ deriv F 0=C 0 := by
 let T:=𝓝[≠](0:ℝ)
 have ht:Tendsto h T (𝓝 0):=h0 ▸ ch.tendsto.mono_left nhdsWithin_le_nhds
 have ct:Tendsto C T (𝓝 (C 0)):=cC.tendsto.mono_left nhdsWithin_le_nhds
 have u:Tendsto (fun t=>F (h t)) T (𝓝 (F 0)):=aF.continuousAt.tendsto.comp ht
 have v:Tendsto (fun t=>a+h t*C t) T (𝓝 a):=by simpa using tendsto_const_nhds.add (ht.mul ct)
 have fa:=tendsto_nhds_unique_of_eventuallyEq u v he
 refine ⟨fa,?_⟩
 have dd:Tendsto (fun t=>dslope F 0 (h t)) T (𝓝 (deriv F 0)):=by
  change Tendsto (dslope F 0 ∘ h) T (𝓝 (deriv F 0))
  rw [←dslope_same F 0]
  exact (continuousAt_dslope_same.mpr aF.differentiableAt).tendsto.comp ht
 refine tendsto_nhds_unique_of_eventuallyEq dd ct ?_
 filter_upwards [he,hn] with t e n
 have hh:=sub_smul_dslope F 0 (h t)
 rw [sub_zero,smul_eq_mul,e,fa] at hh
 apply (mul_right_inj' n).mp
 linarith

theorem sheets_deriv (A:Q→ℝ) (V:Fin 9→ℝ) (f:ℝ→Fin 5→ℝ) (i:Fin 9)
 (aa:AnalyticAt ℝ A (0,0)) (af:∀ j,AnalyticAt ℝ (fun t=>f t j) 0)
 (he:∀ᶠ xy in 𝓝 ((0,0):Q),xy.1≠xy.2 → A (xy.1+xy.2,xy.1*xy.2)=pairSection V f xy.1 xy.2 i):
 A (0,0)=baseSection V f i ∧
 deriv (fun s:ℝ=>A (s,0)) 0=sigmaCoeff f 0 i ∧
 deriv (fun p:ℝ=>A (0,p)) 0=productCoeff f 0 i := by
 obtain ⟨hS,hP,axes,_⟩:=symmetric_axes V f af i
 let T:=𝓝[≠](0:ℝ)
 have ne:∀ᶠ t in T,t≠0:=self_mem_nhdsWithin
 have c1:ContinuousAt (fun t:ℝ=>(t,(0:ℝ))) 0:=continuousAt_id.prodMk continuousAt_const
 have c2:ContinuousAt (fun t:ℝ=>(t,-t)) 0:=continuousAt_id.prodMk continuousAt_id.neg
 have t1:Tendsto (fun t:ℝ=>(t,(0:ℝ))) T (𝓝 ((0,0):Q)):=c1.tendsto.mono_left nhdsWithin_le_nhds
 have t2:Tendsto (fun t:ℝ=>(t,-t)) T (𝓝 ((0,0):Q)):=by simpa using c2.tendsto.mono_left nhdsWithin_le_nhds
 have a1:AnalyticAt ℝ (fun t:ℝ=>A (t,0)) 0:=aa.comp (f:=fun t:ℝ=>(t,0)) (analyticAt_id.prod analyticAt_const)
 have a2:AnalyticAt ℝ (fun t:ℝ=>A (0,t)) 0:=aa.comp (f:=fun t:ℝ=>(0,t)) (analyticAt_const.prod analyticAt_id)
 have e1:∀ᶠ t in T,A (t,0)=baseSection V f i+t*sigmaCoeff f t i:=by
  filter_upwards [t1.eventually he,ne] with t hh hn
  simpa using (hh hn).trans (axes t hn).1
 have e2:∀ᶠ t in T,A (0,-t^2)=baseSection V f i+(-t^2)*productCoeff f t i:=by
  filter_upwards [t2.eventually he,ne] with t hh hn
  have neq:t≠-t:=by intro e;apply hn;linarith
  simpa [sq] using (hh neq).trans (axes t hn).2
 have h1:=slope_arc (fun t:ℝ=>A (t,0)) _ id _ a1 hS.continuousAt rfl continuousAt_id ne e1
 have h2:=slope_arc (fun t:ℝ=>A (0,t)) _ (fun t:ℝ=>-t^2) _ a2 hP.continuousAt (by norm_num) (by fun_prop)
   (ne.mono fun t n=>neg_ne_zero.mpr (pow_ne_zero 2 n)) e2
 exact ⟨h1.1,h1.2,h2.2⟩
/-- At the actual reciprocal-row solution, both independent symmetric-position
coordinate derivatives of every one of the nine recovered energy rows. -/
theorem physical_sheet_columns {y:ℝ} (hy:Phi y=0) (α l e:ℝ) :
 ∃ Y Z:ℝ→ℝ, ∃ L:Q→Fin 5→Q,
 Y 0=y ∧ Z 0=zeroArm y ∧ AnalyticAt ℝ Y 0 ∧ AnalyticAt ℝ Z 0 ∧
 (∀ᶠ t in 𝓝 (0:ℝ),reciprocalRows t (Y t) (Z t)=(0,0)) ∧
 (∀ j,AnalyticAt ℝ (fun p=>L p j) (0,0)) ∧
 ∀ V i, let f:=fun t=>upperFive α l e t (Y t) (Z t)
   AnalyticAt ℝ (eng L V i) (0,0) ∧
   eng L V i (0,0)=baseSection V f i ∧
   deriv (fun s:ℝ=>eng L V i (s,0)) 0 = ∑ j,gCon i j*quadR (fun t=>f t j) 0 ∧
   deriv (fun p:ℝ=>eng L V i (0,p)) 0 =
    -∑ j,(hCon i j*quadR (fun t=>f t j) 0+gCon i j*cubeR (fun t=>f t j) 0) := by
 obtain ⟨Y,Z,L,ey,ez,ay,az,g,la,aa,realSheet⟩:=physical_real_sheet hy α l e
 refine ⟨Y,Z,L,ey,ez,ay,az,g,la,?_⟩
 intro V i
 let f:=fun t=>upperFive α l e t (Y t) (Z t)
 have af:∀j,AnalyticAt ℝ (fun t=>f t j) 0:=fun j=>upperFive_analytic ay az _ _ _ j
 have m:=sheets_deriv (eng L V i) V f i (aa V i) af (realSheet.mono fun xy h ne=>h ne V i)
 refine ⟨aa V i,m.1,m.2.1,m.2.2.trans (symmetric_axes V f af i).2.2.2⟩
#print axioms physical_sheet_columns
#print axioms sheets_deriv
end
end StructureCompetition.Physical45.CompensationRoots.TwoRoot
