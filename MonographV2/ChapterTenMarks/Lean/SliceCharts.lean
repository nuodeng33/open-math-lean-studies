import RealSlice
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Matrix Module Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
def tripleMap (h:Fin 35→Slice3→ℝ) (v:Fin 3→Fin 35) (x:Slice3) : Slice3 := fun i=>h (v i) x
theorem chart_injective (h:Fin 35→Slice3→ℝ) (v:Fin 3→Fin 35)
    (A:∀ i,AnalyticAt ℝ (h i) 0) (I:LinearIndependent ℝ (fun i=>gradient (h (v i)))) :
    Function.Injective (fderiv ℝ (tripleMap h v) 0) := by
  let M:Matrix (Fin 3) (Fin 3) ℝ:=fun i=>gradient (h (v i))
  have hdet:M.det≠0 := ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.linearIndependent_row_iff_isUnit.mp I)).ne_zero
  have hdiff:DifferentiableAt ℝ (tripleMap h v) 0 := differentiableAt_pi.mpr (fun i=>(A _).differentiableAt)
  have cell (i j:Fin 3) : fderiv ℝ (tripleMap h v) 0 (basisVec j) i=M i j :=
   (congrArg (fun L:Slice3→L[ℝ]ℝ=> L (basisVec j)) (fderiv_apply hdiff i)).symm
  have vec (x:Slice3) : fderiv ℝ (tripleMap h v) 0 x=M *ᵥ x := by
    have X:x=∑ i:Fin 3,x i •basisVec i := by funext k;simp [Finset.sum_apply,basisVec]
    conv_lhs=>rw [X,map_sum]
    funext i
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cell]
    exact Finset.sum_congr rfl fun j _=>mul_comm (x j) (M i j)
  intro x y hxy
  apply Matrix.mulVec_injective_of_det_ne_zero hdet
  rw [←vec,←vec,hxy]
theorem wall_joint_chart (h:Fin 35→Slice3→ℝ) (v:Fin 3→Fin 35)
    (A:∀ i,AnalyticAt ℝ (h i) 0) (Z:∀ i,h i 0=0) (I:LinearIndependent ℝ (fun i=>gradient (h (v i)))) :
    ∃ C:OpenPartialHomeomorph Slice3 Slice3, (C:Slice3→Slice3)=tripleMap h v ∧ 0∈C.source ∧
      C (0:Slice3)=0 ∧ AnalyticAt ℝ C.symm (0:Slice3) := by
  let G:=tripleMap h v
  have ha:AnalyticAt ℝ G 0:=analyticAt_pi_iff.mpr (fun i=>A _)
  let L:=fderiv ℝ G 0
  have hi : Function.Injective L.toLinearMap := chart_injective h v A I
  have bij:Function.Bijective L.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (rfl : finrank ℝ Slice3 = finrank ℝ Slice3)).mp hi⟩
  let e:Slice3≃L[ℝ]Slice3 := (LinearEquiv.ofBijective _ bij).toContinuousLinearEquiv
  have he:fderiv ℝ G 0=(e:Slice3→L[ℝ]Slice3):=rfl
  have hstrict:=ha.hasStrictFDerivAt
  rw [he] at hstrict
  let C:=hstrict.toOpenPartialHomeomorph G
  have sc : (0:Slice3)∈C.source := hstrict.mem_toOpenPartialHomeomorph_source
  have cz : G 0=0 := funext fun i=>Z _
  exact ⟨C,rfl,sc,cz,cz ▸ C.analyticAt_symm' sc ha he⟩
theorem joint_isolated (h:Fin 35→Slice3→ℝ) (v:Fin 3→Fin 35)
    (A:∀ i,AnalyticAt ℝ (h i) 0) (Z:∀ i,h i 0=0) (I:LinearIndependent ℝ (fun i=>gradient (h (v i)))) :
    ∀ᶠ x in 𝓝 (0:Slice3), (∀ i,h (v i) x=0) ↔ x=0 := by
  obtain ⟨C,ce,cs,cz,_⟩:=wall_joint_chart h v A Z I
  filter_upwards [C.open_source.mem_nhds cs] with x hx
  refine ⟨?_,fun e i => e ▸ Z _⟩
  intro h'
  apply C.injOn hx cs
  rw [cz,ce];exact funext h'
#print axioms wall_joint_chart
#print axioms joint_isolated
end
end Chapter10.WeakJacobian.Paper.Pert
namespace Chapter10.WeakJacobian.Paper.Pert
open Filter Topology Set Matrix Module Perturbed.Chamber Perturbed.Five StructureCompetition.SevenMarks
noncomputable section
theorem regular_chart_6405 (h:Fin 35→Slice3→ℝ) (A:∀ i,AnalyticAt ℝ (h i) 0) (Z:∀ i,h i 0=0)
    (pat:rankPattern (fun i=>gradient (h i))) (a b c:Fin 35) (hab:a<b) (hbc:b<c) (he:eligible a b c) :
    ∃ C:OpenPartialHomeomorph Slice3 Slice3, (C:Slice3→Slice3)=tripleMap h ![a,b,c] ∧
       0∈C.source ∧ C 0=0 ∧ AnalyticAt ℝ C.symm (0:Slice3) := by
  apply wall_joint_chart h _ A Z
  have eq (z : Fin 35→Fin 3→ℝ) : (fun i : Fin 3=>z (![a,b,c] i))=![z a,z b,z c] := by
    funext i;fin_cases i <;> rfl
  rw [eq (fun i => gradient (h i))]
  exact (pat.2 a b c hab hbc).2 he
theorem isolated_6405 (h:Fin 35→Slice3→ℝ) (A:∀ i,AnalyticAt ℝ (h i) 0) (Z:∀ i,h i 0=0)
    (pat:rankPattern (fun i=>gradient (h i))) :
    ∀ᶠ x in 𝓝 (0:Slice3), ∀ a b c:Fin 35, a<b→b<c→eligible a b c→
      (h a x=0 ∧ h b x=0 ∧ h c x=0 ↔ x=0) := by
  apply Filter.eventually_all.mpr
  intro a
  apply Filter.eventually_all.mpr
  intro b
  apply Filter.eventually_all.mpr
  intro c
  by_cases ab:a<b
  · by_cases bc:b<c
    · by_cases he:eligible a b c
      · obtain ⟨C,ce,cs,cz,_⟩:=regular_chart_6405 h A Z pat a b c ab bc he
        filter_upwards [C.open_source.mem_nhds cs] with x hx
        intro _ _ _
        constructor
        · rintro ⟨h1,h2,h3⟩
          apply C.injOn hx cs
          rw [cz,ce];funext i;fin_cases i
          · exact h1
          · exact h2
          · exact h3
        · rintro rfl;exact ⟨Z _,Z _,Z _⟩
      · exact Filter.Eventually.of_forall fun _ _ _ hh=> (he hh).elim
    · exact Filter.Eventually.of_forall fun _ _ hh=> (bc hh).elim
  · exact Filter.Eventually.of_forall fun _ hh=> (ab hh).elim
#print axioms isolated_6405
end
end Chapter10.WeakJacobian.Paper.Pert
