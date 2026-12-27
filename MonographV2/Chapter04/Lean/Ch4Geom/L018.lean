import Ch4Geom.L017
import Ch4Geom.L012
import Ch4Geom.L016
import Ch4Geom.M012
import Ch4Geom.M055
import Ch4Geom.M001
import Ch4Geom.M003
import Ch4Geom.M005

-- Source ActualBoundaryZeroErasure
section PhysicalPart1
namespace MultiplicationBudget.DropUnion
open Set Metric Topology Filter
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- A true free-face chart erases a unique boundary zero of an actual
physical section. The entire finite remaining zero set is preserved.
A smaller half-ball and its relative frontier are derived from the
original open relative chart, not assumed. -/
theorem erase_actual_boundary_zero
    (s:Rank32.Shape)
    (w:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ R,matVec33 R.val (w R)=0)
    (hD:∀ R,R.val∈Gr8Pi31→w R=e32)
    (hF:({R:FlatActualUnionPoint|w R=0}:Set FlatActualUnionPoint).Finite)
    (ℓ:H →L[ℝ] ℝ) (v x0:H) (hv:ℓ v=1) (hx:ℓ x0=0)
    (ρ:ℝ) (hρ:0<ρ)
    (B:Set H) (hB:B=closedBall x0 ρ ∩ {z | 0≤ℓ z})
    (P:H→FlatActualUnionPoint) (ψ:FlatActualUnionPoint→H)
    (V:Set FlatActualUnionPoint) (hV:IsOpen V)
    (hP:ContinuousOn P B) (hψ:ContinuousOn ψ V)
    (hleft:∀ z∈B,ψ (P z)=z) (hψB:∀ R∈V,ψ R∈B)
    (hright:∀ R∈V,P (ψ R)=R)
    (hxV:P x0∈V) (hxz:w (P x0)=0)
    (hxdrop:(P x0).val∉Gr8Pi31)
    (hxdet:(pivotBlock8 (normPivotIndex s) (P x0).val).det≠0) :
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R,w' R=0↔w R=0 ∧ R≠P x0) := by
  classical
  let Z : Set FlatActualUnionPoint := {R|w R=0} \ {P x0}
  have hZ:Z.Finite:=hF.subset Set.sdiff_subset
  let G₀:Set FlatActualUnionPoint:={R | (pivotBlock8 (normPivotIndex s) R.val).det≠0}
  have hdetcont:Continuous (fun R:FlatActualUnionPoint=>(pivotBlock8 (normPivotIndex s) R.val).det):=
    (continuous_pivotBlock8 _).matrix_det.comp continuous_subtypeVal
  have hG₀:IsOpen G₀:=isOpen_ne_fun hdetcont continuous_const
  let G:Set FlatActualUnionPoint:=Zᶜ ∩ (Subtype.val ⁻¹' Gr8Pi31)ᶜ ∩ G₀ ∩ V
  have hG:IsOpen G:=(((hZ.isClosed.isOpen_compl).inter
    ((isClosed_Gr8Pi31.preimage continuous_subtypeVal).isOpen_compl)).inter hG₀).inter hV
  have hxG:P x0∈G:=by
    refine ⟨⟨⟨?_,hxdrop⟩,hxdet⟩,hxV⟩
    intro h
    exact h.2 (mem_singleton _)
  have hxB:x0∈B:=by rw [hB];exact ⟨mem_closedBall_self hρ.le,hx.ge⟩
  have hN:P ⁻¹' G∈𝓝[B] x0:=(hP x0 hxB) (hG.mem_nhds hxG)
  obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhdsWithin_iff.mp hN
  let d:=min ε ρ
  have hd:0<d:=lt_min hε hρ
  let r:=d/2
  have hr:0<r:=by dsimp [r];positivity
  let t:=d/(8*(‖v‖+1))
  have ht:0<t:=by dsimp [t];positivity
  let y:=x0-t • v
  have hy:ℓ y<0:=by
    change ℓ (x0-t • v)<0
    rw [map_sub,map_smul,hx,hv,smul_eq_mul,mul_one,zero_sub]
    exact neg_lt_zero.mpr ht
  have hdist:‖x0-y‖<r/2:=by
    change ‖x0-(x0-t • v)‖<r/2
    rw [show x0-(x0-t • v)=t • v by abel,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    dsimp [t,r]
    rw [div_mul_eq_mul_div,div_lt_iff₀ (show 0<8*(‖v‖+1) by positivity)]
    nlinarith [norm_nonneg v,mul_nonneg hd.le (norm_nonneg v)]
  let K:=closedBall y r∩{z:H|0≤ℓ z}
  have hKdist (z:H) (hz:z∈K):dist z x0<d:=by
    have hz' := Metric.mem_closedBall.mp hz.1
    have hh : dist y x0 < r/2:=by rw [dist_comm,dist_eq_norm];exact hdist
    have ht' := dist_triangle z y x0
    dsimp [r] at hz' hh
    linarith
  have hKB:K⊆B:=by
    intro z hz
    rw [hB]
    exact ⟨Metric.mem_closedBall.mpr ((hKdist z hz).le.trans (min_le_right _ _)),hz.2⟩
  have hKG:MapsTo P K G:=by
    intro z hz
    exact hsub ⟨Metric.mem_ball.mpr ((hKdist z hz).trans_le (min_le_left _ _)),hKB hz⟩
  have hKV:MapsTo P K V:=fun z hz=>(hKG hz).2
  have hxK:x0∈K:=⟨Metric.mem_closedBall.mpr (by rw [dist_eq_norm];linarith),hx.ge⟩
  have hψV:∀ R∈V,0≤ℓ (ψ R):=by
    intro R hR
    have h:=hψB R hR
    rw [hB] at h
    exact h.2
  have hleftK:∀ z∈K,ψ (P z)=z:=fun z hz=>hleft z (hKB hz)
  obtain ⟨hc,hψT,hfront⟩:=actual_half_ball_frontier ℓ 0 y r K rfl P ψ V hV
    (hP.mono hKB) hψ hKV hψV hleftK hright
  have hdrop:∀ R∈P '' K,R.val∉Gr8Pi31:=by
    rintro _ ⟨z,hz,rfl⟩
    exact (hKG hz).1.1.2
  have hdet:∀ z∈K,(pivotBlock8 (normPivotIndex s) (P z).val).det≠0:=
    fun z hz=>(hKG hz).1.2
  have hzero:∀ z∈K,w (P z)=0↔z=x0:=by
    intro z hz
    constructor
    · intro hz0
      have heq:P z=P x0:=by
        by_contra hne
        exact (hKG hz).1.1.1 ⟨hz0,hne⟩
      rw [←hleftK z hz,heq,hleftK x0 hxK]
    · rintro rfl;exact hxz
  obtain ⟨w',hw',hperp',hD',hout,hin⟩:=erase_actual_pivot_half_patch s w hw hperp hD
    ℓ 0 x0 y hr hdist hx.ge hy K rfl P ψ (hP.mono hKB)
    (P '' K) rfl hc hψT hleftK hfront hdrop hdet hzero
  refine ⟨w',hw',hperp',hD',?_⟩
  intro R
  by_cases hR:R∈P '' K
  · obtain ⟨z,hz,rfl⟩:=hR
    have hR':P z∈P '' K:=⟨z,hz,rfl⟩
    constructor
    · intro hh;exact False.elim (hin _ hR' hh)
    · intro hh
      exact False.elim (hh.2 (congrArg P ((hzero z hz).mp hh.1)))
  · rw [hout R hR]
    constructor
    · intro hz
      exact ⟨hz,fun he=>hR ⟨x0,hxK,he.symm⟩⟩
    · exact And.left

#print axioms erase_actual_boundary_zero
end
end MultiplicationBudget.DropUnion

end PhysicalPart1

-- Source ActualACFreeEdgeErasure
section PhysicalPart2
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1800

/-- Original A half-space parameter. -/
def actualAHalfTau : ACompleteCoordComponents →L[ℝ] ℝ where
  toFun z := z.2.2.2.2.1
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl
  cont := by fun_prop

/-- Original C half-space parameter. -/
def actualCHalfTau : CCompleteCoordComponents →L[ℝ] ℝ where
  toFun z := z.2.2.2.1
  map_add' := by intro x y; rfl
  map_smul' := by intro a x; rfl
  cont := by fun_prop

/-- Erase the actual A free-edge zero once transported to the original
generic incident free edge, preserving the entire remaining zero set. -/
theorem erase_actual_A_free_edge_zero (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .square16 u) p=p)
    (w:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ R,matVec33 R.val (w R)=0)
    (hD:∀ R,R.val∈Gr8Pi31→w R=e32)
    (hF:({R:FlatActualUnionPoint|w R=0}:Set FlatActualUnionPoint).Finite)
    (Q:FlatActualUnionPoint) (hQ:Q.val=aHalfProj u (aRawMean u) (aEdgeK u) 0)
    (hQz:w Q=0) :
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R,w' R=0↔w R=0 ∧ R≠Q) := by
  let v:=aRawMean u
  let e:=aHalfProj u v (aEdgeK u) 0
  let x0:=aHalfCoordCenter u v
  obtain ⟨r,hr,δ,hδ,P,ψ,V,hVeq,hV,hP,hψ,hcenter,_,hleft,hψB,hright⟩:=
    actualA_incident_half_chart u hp hfix
  let B:=closedBall x0 r∩{z:ACompleteCoordComponents|0≤actualAHalfTau z}
  let dir:ACompleteCoordComponents:=(0,0,0,0,1,0)
  have hv:actualAHalfTau dir=1:=rfl
  have hx:actualAHalfTau x0=0:=rfl
  have hxV:P x0∈V:=by
    rw [hVeq]
    simp only [Set.mem_ofPred_eq]
    rw [hcenter];exact mem_ball_self hδ
  have hPQ:P x0=Q:=Subtype.ext (hcenter.trans hQ.symm)
  have hxz:w (P x0)=0:=by rw [hPQ];exact hQz
  have hxdrop:(P x0).val∉Gr8Pi31:=by
    rw [hcenter];exact aHalfProj_not_drop u v (aEdgeK u) 0
  have hxdet:(pivotBlock8 (normPivotIndex .square16) (P x0).val).det≠0:=by
    rw [hcenter];exact aHalfProj_pivot u v (aEdgeK u) 0
  obtain ⟨w',h1,h2,h3,h4⟩:=erase_actual_boundary_zero .square16 w hw hperp hD hF
    actualAHalfTau dir x0 hv hx r hr B rfl P ψ V hV hP hψ hleft hψB hright
    hxV hxz hxdrop hxdet
  rw [hPQ] at h4
  exact ⟨w',h1,h2,h3,h4⟩

/-- The parallel C erasure uses the actual original terminal and mean
parameters and the original degree-24 pivot. -/
theorem erase_actual_C_free_edge_zero (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .product24 u) p=p)
    (w:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ R,matVec33 R.val (w R)=0)
    (hD:∀ R,R.val∈Gr8Pi31→w R=e32)
    (hF:({R:FlatActualUnionPoint|w R=0}:Set FlatActualUnionPoint).Finite)
    (Q:FlatActualUnionPoint)
    (hQ:Q.val=cHalfProj u (cRawMean u) cEdgeK (cRawFinalA u) (cRawFinalB u) 0)
    (hQz:w Q=0) :
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R,w' R=0↔w R=0 ∧ R≠Q) := by
  let v:=cRawMean u
  let a:=cRawFinalA u
  let b:=cRawFinalB u
  let e:=cHalfProj u v cEdgeK a b 0
  let x0:=cHalfCoordCenter u v a b
  obtain ⟨r,hr,δ,hδ,P,ψ,V,hVeq,hV,hP,hψ,hcenter,_,hleft,hψB,hright⟩:=
    actualC_incident_half_chart u hp hfix
  let B:=closedBall x0 r∩{z:CCompleteCoordComponents|0≤actualCHalfTau z}
  let dir:CCompleteCoordComponents:=(0,0,0,1,0,0,0)
  have hv:actualCHalfTau dir=1:=rfl
  have hx:actualCHalfTau x0=0:=rfl
  have hxV:P x0∈V:=by
    rw [hVeq]
    simp only [Set.mem_ofPred_eq]
    rw [hcenter];exact mem_ball_self hδ
  have hPQ:P x0=Q:=Subtype.ext (hcenter.trans hQ.symm)
  have hxz:w (P x0)=0:=by rw [hPQ];exact hQz
  have hxdrop:(P x0).val∉Gr8Pi31:=by
    rw [hcenter];exact cHalfProj_not_drop u v cEdgeK a b 0
  have hxdet:(pivotBlock8 (normPivotIndex .product24) (P x0).val).det≠0:=by
    rw [hcenter];exact cHalfProj_pivot u v cEdgeK a b 0
  obtain ⟨w',h1,h2,h3,h4⟩:=erase_actual_boundary_zero .product24 w hw hperp hD hF
    actualCHalfTau dir x0 hv hx r hr B rfl P ψ V hV hP hψ hleft hψB hright
    hxV hxz hxdrop hxdet
  rw [hPQ] at h4
  exact ⟨w',h1,h2,h3,h4⟩

#print axioms erase_actual_A_free_edge_zero
#print axioms erase_actual_C_free_edge_zero
end
end MultiplicationBudget.DropUnion

end PhysicalPart2

-- Source ActualAGenericInteriorErasureGerm
section PhysicalPart3
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- Erasure of an original generic ordinary A zero using its actual
retained path and its original free half neighborhood. Fixed other physical
zeros are untouched. If the free endpoint is already another zero, the
caller can instead erase that actual boundary zero directly. -/
theorem erase_actual_A_generic_interior_germ (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .square16 u) p=p)
    (X:FlatActualUnionPoint) (hX:X.val=normProj25 .square16 u)
    (F:Set FlatActualUnionPoint) (hF:F.Finite) (hXF:X∉F)
    (hEF:∀ R∈F,R.val≠aHalfProj u (aRawMean u) (aEdgeK u) 0)
    (w₀:FlatActualUnionPoint→E32) (h:ActualSectionZerosGerm F X w₀):
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧ (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R,w' R=0↔R∈F) ∧ (∀ R∈F,w' =ᶠ[𝓝 R] w₀) := by
  let v:=aRawMean u
  let e:=aHalfProj u v (aEdgeK u) 0
  let x0:=aHalfCoordCenter u v
  obtain ⟨r,hr,δ,hδ,P,ψ,V,hVeq,hV,hP,hψ,hcenter,_,hleft,hψB,hright⟩:=
    actualA_incident_half_chart u hp hfix
  let B:=closedBall x0 r∩{z:ACompleteCoordComponents|0≤actualAHalfTau z}
  let dir:ACompleteCoordComponents:=(0,0,0,0,1,0)
  have hv:actualAHalfTau dir=1:=rfl
  have hx:actualAHalfTau x0=0:=rfl
  have hxV:P x0∈V:=by
    rw [hVeq];simp only [Set.mem_ofPred_eq];rw [hcenter];exact mem_ball_self hδ
  have hxF:P x0∉F:=fun hR=>hEF (P x0) hR hcenter
  have hxdrop:(P x0).val∉Gr8Pi31:=by
    rw [hcenter];exact aHalfProj_not_drop u v (aEdgeK u) 0
  have hxdet:(pivotBlock8 (normPivotIndex .square16) (P x0).val).det≠0:=by
    rw [hcenter];exact aHalfProj_pivot u v (aEdgeK u) 0
  obtain ⟨N,hNo,hN,hErase⟩:=erase_actual_near_free_half_germ .square16 F hF w₀ actualAHalfTau
    dir x0 hv hx r hr B rfl P ψ V hV hP hψ hleft hψB hright hxV hxF hxdrop hxdet
  by_cases he:X=P x0
  · subst X
    exact hErase _ hN h
  obtain ⟨_,_,hpath,_⟩:=actualA_generic_incident_charted_free_path u hp hfix
  let S:Set FlatActualUnionPoint := (Subtype.val:FlatActualUnionPoint→Mat33) ⁻¹' aActualChartedFiniteLocus
  have hjoined:JoinedIn (S∪{P x0}) X (P x0):=by
    rw [←hX,←hcenter] at hpath
    obtain ⟨γ,hγ⟩:=hpath
    have hreal (t:unitInterval):γ t∈OmegaUnion:=by
      rcases hγ t with ha|hb
      · exact Or.inl (Or.inl (aActualChartedFiniteLocus_guard ha).1)
      · have hb':γ t=(P x0).val:=mem_singleton_iff.mp hb
        exact hb'.symm ▸ (P x0).property
    let γ' : Path X (P x0) :=
      { toFun := fun t => ⟨γ t, hreal t⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    refine ⟨γ', ?_⟩
    intro t
    rcases hγ t with ha|hb
    · exact Or.inl ha
    · exact Or.inr (mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hb)))
  have hXS:X∈S:=hjoined.source_mem.resolve_right (fun hh=>he (mem_singleton_iff.mp hh))
  obtain ⟨Y,hYN,_,hY⟩:=actual_section_approach_free_edge_germ actualA_charted_locus_open hF w₀
    (fun Q hQ=>(aActualChartedFiniteLocus_guard hQ).2.1)
    (fun Q hQ=>actualA_charted_locus_pivot_chart Q hQ)
    hXS hXF hxF hjoined h N hNo hN
  exact hErase Y hYN hY

#print axioms erase_actual_A_generic_interior_germ
end
end MultiplicationBudget.DropUnion

end PhysicalPart3

-- Source ActualCGenericInteriorErasureGerm
section PhysicalPart4
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 900000

/-- Erasure of an original generic ordinary C zero using its actual
retained path and its original free half neighborhood. Fixed other physical
zeros are untouched. If the free endpoint is already another zero, the
caller can instead erase that actual boundary zero directly. -/
theorem erase_actual_C_generic_interior_germ (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .product24 u) p=p)
    (X:FlatActualUnionPoint) (hX:X.val=normProj25 .product24 u)
    (F:Set FlatActualUnionPoint) (hF:F.Finite) (hXF:X∉F)
    (hEF:∀ R∈F,R.val≠cHalfProj u (cRawMean u) cEdgeK (cRawFinalA u) (cRawFinalB u) 0)
    (w₀:FlatActualUnionPoint→E32) (h:ActualSectionZerosGerm F X w₀):
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧ (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R,w' R=0↔R∈F) ∧ (∀ R∈F,w' =ᶠ[𝓝 R] w₀) := by
  let v:=cRawMean u
  let a:=cRawFinalA u
  let b:=cRawFinalB u
  let e:=cHalfProj u v cEdgeK a b 0
  let x0:=cHalfCoordCenter u v a b
  obtain ⟨r,hr,δ,hδ,P,ψ,V,hVeq,hV,hP,hψ,hcenter,_,hleft,hψB,hright⟩:=
    actualC_incident_half_chart u hp hfix
  let B:=closedBall x0 r∩{z:CCompleteCoordComponents|0≤actualCHalfTau z}
  let dir:CCompleteCoordComponents:=(0,0,0,1,0,0,0)
  have hv:actualCHalfTau dir=1:=rfl
  have hx:actualCHalfTau x0=0:=rfl
  have hxV:P x0∈V:=by
    rw [hVeq];simp only [Set.mem_ofPred_eq];rw [hcenter];exact mem_ball_self hδ
  have hxF:P x0∉F:=fun hR=>hEF (P x0) hR hcenter
  have hxdrop:(P x0).val∉Gr8Pi31:=by
    rw [hcenter];exact cHalfProj_not_drop u v cEdgeK a b 0
  have hxdet:(pivotBlock8 (normPivotIndex .product24) (P x0).val).det≠0:=by
    rw [hcenter];exact cHalfProj_pivot u v cEdgeK a b 0
  obtain ⟨N,hNo,hN,hErase⟩:=erase_actual_near_free_half_germ .product24 F hF w₀ actualCHalfTau
    dir x0 hv hx r hr B rfl P ψ V hV hP hψ hleft hψB hright hxV hxF hxdrop hxdet
  by_cases he:X=P x0
  · subst X
    exact hErase _ hN h
  obtain ⟨_,_,hpath,_⟩:=actualC_generic_incident_charted_free_path u hp hfix
  let S:Set FlatActualUnionPoint := (Subtype.val:FlatActualUnionPoint→Mat33) ⁻¹' cActualChartedFiniteLocus
  have hjoined:JoinedIn (S∪{P x0}) X (P x0):=by
    rw [←hX,←hcenter] at hpath
    obtain ⟨γ,hγ⟩:=hpath
    have hreal (t:unitInterval):γ t∈OmegaUnion:=by
      rcases hγ t with ha|hb
      · exact Or.inr (cActualChartedFiniteLocus_guard ha).1
      · have hb':γ t=(P x0).val:=mem_singleton_iff.mp hb
        exact hb'.symm ▸ (P x0).property
    let γ' : Path X (P x0) :=
      { toFun := fun t => ⟨γ t, hreal t⟩
        continuous_toFun := γ.continuous.subtype_mk _
        source' := Subtype.ext γ.source
        target' := Subtype.ext γ.target }
    refine ⟨γ', ?_⟩
    intro t
    rcases hγ t with ha|hb
    · exact Or.inl ha
    · exact Or.inr (mem_singleton_iff.mpr (Subtype.ext (mem_singleton_iff.mp hb)))
  have hXS:X∈S:=hjoined.source_mem.resolve_right (fun hh=>he (mem_singleton_iff.mp hh))
  obtain ⟨Y,hYN,_,hY⟩:=actual_section_approach_free_edge_germ actualC_charted_locus_open hF w₀
    (fun Q hQ=>(cActualChartedFiniteLocus_guard hQ).2.1)
    (fun Q hQ=>actualC_charted_locus_pivot_chart Q hQ)
    hXS hXF hxF hjoined h N hNo hN
  exact hErase Y hYN hY

#print axioms erase_actual_C_generic_interior_germ
end
end MultiplicationBudget.DropUnion

end PhysicalPart4

-- Source ActualACFreeEdgeErasureGerm
section PhysicalPart5
namespace MultiplicationBudget.DropUnion
open Set Metric Topology
noncomputable section
set_option maxRecDepth 1800

/-- Erase the actual A free-edge zero once transported to the original
generic incident free edge, preserving the entire remaining zero set. -/
theorem erase_actual_A_free_edge_zero_germ (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .square16 u) p=p)
    (F:Set FlatActualUnionPoint) (hF:F.Finite) (w₀:FlatActualUnionPoint→E32)
    (Q:FlatActualUnionPoint) (hQ:Q.val=aHalfProj u (aRawMean u) (aEdgeK u) 0)
    (hQF:Q∉F) (h:ActualSectionZerosGerm F Q w₀) :
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R,w' R=0↔R∈F) ∧ (∀ R∈F,w' =ᶠ[𝓝 R] w₀) := by
  let v:=aRawMean u
  let e:=aHalfProj u v (aEdgeK u) 0
  let x0:=aHalfCoordCenter u v
  obtain ⟨r,hr,δ,hδ,P,ψ,V,hVeq,hV,hP,hψ,hcenter,_,hleft,hψB,hright⟩:=
    actualA_incident_half_chart u hp hfix
  let B:=closedBall x0 r∩{z:ACompleteCoordComponents|0≤actualAHalfTau z}
  let dir:ACompleteCoordComponents:=(0,0,0,0,1,0)
  have hv:actualAHalfTau dir=1:=rfl
  have hx:actualAHalfTau x0=0:=rfl
  have hxV:P x0∈V:=by
    rw [hVeq]
    simp only [Set.mem_ofPred_eq]
    rw [hcenter];exact mem_ball_self hδ
  have hPQ:P x0=Q:=Subtype.ext (hcenter.trans hQ.symm)
  have hxF:P x0∉F:=by rw [hPQ];exact hQF
  have hxdrop:(P x0).val∉Gr8Pi31:=by
    rw [hcenter];exact aHalfProj_not_drop u v (aEdgeK u) 0
  have hxdet:(pivotBlock8 (normPivotIndex .square16) (P x0).val).det≠0:=by
    rw [hcenter];exact aHalfProj_pivot u v (aEdgeK u) 0
  obtain ⟨_N,_hNo,hN,hErase⟩:=erase_actual_near_free_half_germ .square16 F hF w₀
    actualAHalfTau dir x0 hv hx r hr B rfl P ψ V hV hP hψ hleft hψB hright hxV hxF hxdrop hxdet
  have hsec:ActualSectionZerosGerm F (P x0) w₀:=by rw [hPQ];exact h
  exact hErase _ hN hsec

/-- The parallel C erasure uses the actual original terminal and mean
parameters and the original degree-24 pivot. -/
theorem erase_actual_C_free_edge_zero_germ (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .product24 u) p=p)
    (F:Set FlatActualUnionPoint) (hF:F.Finite) (w₀:FlatActualUnionPoint→E32)
    (Q:FlatActualUnionPoint)
    (hQ:Q.val=cHalfProj u (cRawMean u) cEdgeK (cRawFinalA u) (cRawFinalB u) 0)
    (hQF:Q∉F) (h:ActualSectionZerosGerm F Q w₀) :
    ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
      (∀ R,matVec33 R.val (w' R)=0) ∧
      (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
      (∀ R,w' R=0↔R∈F) ∧ (∀ R∈F,w' =ᶠ[𝓝 R] w₀) := by
  let v:=cRawMean u
  let a:=cRawFinalA u
  let b:=cRawFinalB u
  let e:=cHalfProj u v cEdgeK a b 0
  let x0:=cHalfCoordCenter u v a b
  obtain ⟨r,hr,δ,hδ,P,ψ,V,hVeq,hV,hP,hψ,hcenter,_,hleft,hψB,hright⟩:=
    actualC_incident_half_chart u hp hfix
  let B:=closedBall x0 r∩{z:CCompleteCoordComponents|0≤actualCHalfTau z}
  let dir:CCompleteCoordComponents:=(0,0,0,1,0,0,0)
  have hv:actualCHalfTau dir=1:=rfl
  have hx:actualCHalfTau x0=0:=rfl
  have hxV:P x0∈V:=by
    rw [hVeq]
    simp only [Set.mem_ofPred_eq]
    rw [hcenter];exact mem_ball_self hδ
  have hPQ:P x0=Q:=Subtype.ext (hcenter.trans hQ.symm)
  have hxF:P x0∉F:=by rw [hPQ];exact hQF
  have hxdrop:(P x0).val∉Gr8Pi31:=by
    rw [hcenter];exact cHalfProj_not_drop u v cEdgeK a b 0
  have hxdet:(pivotBlock8 (normPivotIndex .product24) (P x0).val).det≠0:=by
    rw [hcenter];exact cHalfProj_pivot u v cEdgeK a b 0
  obtain ⟨_N,_hNo,hN,hErase⟩:=erase_actual_near_free_half_germ .product24 F hF w₀
    actualCHalfTau dir x0 hv hx r hr B rfl P ψ V hV hP hψ hleft hψB hright hxV hxF hxdrop hxdet
  have hsec:ActualSectionZerosGerm F (P x0) w₀:=by rw [hPQ];exact h
  exact hErase _ hN hsec

#print axioms erase_actual_A_free_edge_zero_germ
#print axioms erase_actual_C_free_edge_zero_germ
end
end MultiplicationBudget.DropUnion

end PhysicalPart5

-- Source ActualACGenericIncidenceExclusive
section PhysicalPart6
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxRecDepth 1800
set_option maxHeartbeats 800000

/-- Any original algebraically generic actual A incidence is absent from
both competing actual compact closures, without additionally assuming
frontier avoidance. The positive representative belongs to the same ray
of the original program and its real normal chart. -/
theorem actualA_generic_incident_exclusive (u:Fin 25→ℝ) {p:E32}
    (hg:AlgebraicIndependent ℚ p) (hi:matVec33 (normProj25 .square16 u) p=p):
    normProj25 .square16 u∉OmegaB ∧ normProj25 .square16 u∉OmegaC:=by
  have hraw:=norm_params_independent_of_fix .square16 u hg hi
  obtain ⟨hD0,_,hω,hD⟩:=actualA_open_guards u hraw
  obtain ⟨z,hz,he⟩:=aGenericActualInPositiveFiber u hraw
  let n:=aEdgeNorm u (aRawMean u) z
  have hp:bCenteredPrefix n=bCenteredPrefix u:=rfl
  have ha:aShiftA n=aShiftA u:=rfl
  have hb:aShiftB n=aShiftB u:=rfl
  have hωn:(bCenteredPrefix n).h+aShiftA n-(bCenteredPrefix n).d0≠0:=by rw [hp,ha];exact hω
  have hDn:(bCenteredPrefix n).D_guard (aShiftA n) (aShiftB n)≠0:=by rw [hp,ha,hb];exact hD
  have hD0n:(bCenteredPrefix n).D0_drop≠0:=by rw [hp];exact hD0
  obtain ⟨hq,hret⟩:=aPositiveFiber_actual_guard u (aRawMean u) z hz
  have hguard:=aFiniteChartRead_guard_actual n hωn hDn hD0n hq hret
  have hex:=aFiniteForward_exclusive (aFiniteChartRead (normProj25 .square16 n)) hguard
  rw [aFiniteForward_recovers_actual n hωn hDn hD0n hq hret] at hex
  change normProj25 .square16 n=normProj25 .square16 u at he
  rw [he] at hex
  exact hex

/-- The true upper C pivot alone rules out both lower compact history closures. -/
theorem actualC_incident_exclusive (u:Fin 25→ℝ):
    normProj25 .product24 u∉OmegaA ∧ normProj25 .product24 u∉OmegaB:=by
  have hd:=actual_norm_pivot_det .product24 u
  exact ⟨lower_actualSpaces_closure_avoids_pivot .product24 .square16 (by decide) hd,
    lower_actualSpaces_closure_avoids_pivot .product24 .product20 (by decide) hd⟩

#print axioms actualA_generic_incident_exclusive
#print axioms actualC_incident_exclusive
end
end MultiplicationBudget.DropUnion

end PhysicalPart6

-- Source ActualACEraseOneGerm
section PhysicalPart7
namespace MultiplicationBudget.DropUnion
open Set Filter Topology
noncomputable section
set_option maxHeartbeats 900000

private theorem sectionZerosGerm_current
    (w w₀:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ R,matVec33 R.val (w R)=0) (hD:∀ R,R.val∈Gr8Pi31→w R=e32)
    (hgerm:∀ R,w R=0→w =ᶠ[𝓝 R] w₀) (X:FlatActualUnionPoint) (hx:w X=0) :
    ActualSectionZerosGerm ({R|w R=0}\{X}) X w₀ := by
  refine ⟨w,hw,hperp,hD,?_,fun R hR=>hgerm R hR.1⟩
  intro R
  by_cases he:R=X
  · subst R;simp [hx]
  · constructor
    · intro hz;exact Or.inl ⟨hz,he⟩
    · rintro (h|h)
      · exact h.1
      · exact (he h).elim

/-- One actual original A zero is removed. If its chosen free edge already
contains another zero, remove that physical edge zero instead. This avoids
any extra assumption about the fixed finite other zero set. -/
theorem erase_one_actual_A_germ (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .square16 u) p=p)
    (X:FlatActualUnionPoint) (hX:X.val=normProj25 .square16 u)
    (w w₀:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ R,matVec33 R.val (w R)=0)
    (hD:∀ R,R.val∈Gr8Pi31→w R=e32)
    (hZ:({R:FlatActualUnionPoint|w R=0}:Set FlatActualUnionPoint).Finite) (hXzero:w X=0)
    (hgerm:∀ R,w R=0→w =ᶠ[𝓝 R] w₀):
    ∃ Y:FlatActualUnionPoint,w Y=0 ∧ Y.val∈OmegaA ∧ Y.val∉OmegaB ∧
      ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
        (∀ R,matVec33 R.val (w' R)=0) ∧
        (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
        (∀ R,w' R=0↔w R=0 ∧ R≠Y) ∧ (∀ R,w' R=0→w' =ᶠ[𝓝 R] w₀) := by
  classical
  let F:Set FlatActualUnionPoint:={R|w R=0}\{X}
  have hF:F.Finite:=hZ.subset sdiff_subset
  have hXF:X∉F:=fun he=>he.2 (mem_singleton _)
  by_cases hEdge:∃ Y∈F,Y.val=aHalfProj u (aRawMean u) (aEdgeK u) 0
  · obtain ⟨Y,hY,hYeq⟩:=hEdge
    let FY:Set FlatActualUnionPoint:={R|w R=0}\{Y}
    have hFY:FY.Finite:=hZ.subset sdiff_subset
    have hYF:Y∉FY:=fun h=>h.2 (mem_singleton _)
    obtain ⟨w',h1,h2,h3,h4,h5⟩:=erase_actual_A_free_edge_zero_germ
      u hp hfix FY hFY w₀ Y hYeq hYF (sectionZerosGerm_current w w₀ hw hperp hD hgerm Y hY.1)
    refine ⟨Y,hY.1,?_,?_,w',h1,h2,h3,fun R=>h4 R,fun R hR=>h5 R ((h4 R).mp hR)⟩
    · rw [hYeq]
      exact aHalfProj_boundary_mem_OmegaA u _ _
    · have hi:=norm_params_independent_of_fix .square16 u hp hfix
      obtain ⟨hD0,hχ,hω,hD⟩:=actualA_open_guards u hi
      obtain ⟨r,hr,_δ,_hδ,hg,_hImage,_⟩:=aActualGuardedRelativeHalfImage u (aRawMean u) hω hD hD0 hχ
      have he:=aHalfForward_exclusive (aHalfCoordCenter u (aRawMean u))
        (hg ⟨Metric.mem_closedBall_self hr.le,by change (0:ℝ)≤0;exact le_rfl⟩)
      rw [aHalfCoordCenter_actual u (aRawMean u) hω hD hD0 hχ] at he
      rw [hYeq]; exact he.1
  · have hsec:ActualSectionZerosGerm F X w₀:=
      sectionZerosGerm_current w w₀ hw hperp hD hgerm X hXzero
    obtain ⟨w',hw',hperp',hD',hzero,hg'⟩:=erase_actual_A_generic_interior_germ
      u hp hfix X hX F hF hXF (fun R hR he=>hEdge ⟨R,hR,he⟩) w₀ hsec
    exact ⟨X,hXzero,by rw [hX];exact subset_closure (aNormProj_actual u),
      by rw [hX];exact (actualA_generic_incident_exclusive u hp hfix).1,w',hw',hperp',hD',fun R=>hzero R,fun R hR=>hg' R ((hzero R).mp hR)⟩

/-- Original C counterpart, preserving the entire remaining finite set. -/
theorem erase_one_actual_C_germ (u:Fin 25→ℝ) {p:E32}
    (hp:AlgebraicIndependent ℚ p) (hfix:matVec33 (normProj25 .product24 u) p=p)
    (X:FlatActualUnionPoint) (hX:X.val=normProj25 .product24 u)
    (w w₀:FlatActualUnionPoint→E32) (hw:Continuous w)
    (hperp:∀ R,matVec33 R.val (w R)=0)
    (hD:∀ R,R.val∈Gr8Pi31→w R=e32)
    (hZ:({R:FlatActualUnionPoint|w R=0}:Set FlatActualUnionPoint).Finite) (hXzero:w X=0)
    (hgerm:∀ R,w R=0→w =ᶠ[𝓝 R] w₀):
    ∃ Y:FlatActualUnionPoint,w Y=0 ∧ Y.val∈OmegaC ∧ Y.val∉OmegaB ∧
      ∃ w':FlatActualUnionPoint→E32,Continuous w' ∧
        (∀ R,matVec33 R.val (w' R)=0) ∧
        (∀ R,R.val∈Gr8Pi31→w' R=e32) ∧
        (∀ R,w' R=0↔w R=0 ∧ R≠Y) ∧ (∀ R,w' R=0→w' =ᶠ[𝓝 R] w₀) := by
  classical
  let F:Set FlatActualUnionPoint:={R|w R=0}\{X}
  have hF:F.Finite:=hZ.subset sdiff_subset
  have hXF:X∉F:=fun he=>he.2 (mem_singleton _)
  by_cases hEdge:∃ Y∈F,Y.val=cHalfProj u (cRawMean u) cEdgeK (cRawFinalA u) (cRawFinalB u) 0
  · obtain ⟨Y,hY,hYeq⟩:=hEdge
    let FY:Set FlatActualUnionPoint:={R|w R=0}\{Y}
    have hFY:FY.Finite:=hZ.subset sdiff_subset
    have hYF:Y∉FY:=fun h=>h.2 (mem_singleton _)
    obtain ⟨w',h1,h2,h3,h4,h5⟩:=erase_actual_C_free_edge_zero_germ
      u hp hfix FY hFY w₀ Y hYeq hYF (sectionZerosGerm_current w w₀ hw hperp hD hgerm Y hY.1)
    refine ⟨Y,hY.1,?_,?_,w',h1,h2,h3,fun R=>h4 R,fun R hR=>h5 R ((h4 R).mp hR)⟩
    · rw [hYeq]
      exact cHalfProj_boundary_mem_OmegaC u _ _ _ _
    · rw [hYeq]
      exact (cHalfBoundary_exclusive u (cRawMean u) cEdgeK (cRawFinalA u) (cRawFinalB u)).2.2.2
  · have hsec:ActualSectionZerosGerm F X w₀:=
      sectionZerosGerm_current w w₀ hw hperp hD hgerm X hXzero
    obtain ⟨w',hw',hperp',hD',hzero,hg'⟩:=erase_actual_C_generic_interior_germ
      u hp hfix X hX F hF hXF (fun R hR he=>hEdge ⟨R,hR,he⟩) w₀ hsec
    exact ⟨X,hXzero,by rw [hX];exact subset_closure (cNormProj_actual u),
      by rw [hX];exact (actualC_incident_exclusive u).2,w',hw',hperp',hD',fun R=>hzero R,fun R hR=>hg' R ((hzero R).mp hR)⟩

#print axioms erase_one_actual_A_germ
#print axioms erase_one_actual_C_germ
end
end MultiplicationBudget.DropUnion

end PhysicalPart7

-- Source ActualCollarGenericUnion
section PhysicalPart8
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section

/-- The original chosen generic target has a genuinely finite zero set on the
whole actual compact union, not merely on three separate parameter spaces.
Every one of its physical zeros has an original normalized representation with
algebraically independent gate coordinates and transverse true residual; all
other normalized representations have the same independence guarantee. -/
theorem actual_collar_generic_union :
    ∃ p:Point33, 0<p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p∉closure (outputCone actualFrontierUnion) ∧
      ({R:FlatActualUnionPoint|collarSection p R.val=0}:Set FlatActualUnionPoint).Finite ∧
      ∀ R:FlatActualUnionPoint,collarSection p R.val=0→
        (∃ (s:Rank32.Shape) (u:GatePoint25),normProj25 s u=R.val ∧
          AlgebraicIndependent ℚ u ∧ normResidual25 s p u=0 ∧
          ∃ A:GatePoint25 ≃L[ℝ] (Nonpivot25 s→ℝ),
            HasStrictFDerivAt (normResidual25 s p) A.toContinuousLinearMap u) ∧
        (∀ (s:Rank32.Shape) (u:GatePoint25),normProj25 s u=R.val→AlgebraicIndependent ℚ u):=by
  obtain ⟨p,hp,hi,ho,hA,hB,hC,hAactual,hBactual,hCactual⟩:=actual_generic_compact_zeros
  have hF:({P:Mat33|P∈OmegaUnion ∧ collarSection p P=0}:Set Mat33).Finite:=by
    apply ((hA.union hB).union hC).subset
    intro Q hQ
    have hm:Q∈OmegaA∪OmegaB∪OmegaC:=hQ.1
    rcases hm with (ha|hb)|hc
    · exact Or.inl (Or.inl ⟨ha,hQ.2⟩)
    · exact Or.inl (Or.inr ⟨hb,hQ.2⟩)
    · exact Or.inr ⟨hc,hQ.2⟩
  have hsub:({R:FlatActualUnionPoint|collarSection p R.val=0}:Set FlatActualUnionPoint)=
    (fun R:FlatActualUnionPoint=>R.val) ⁻¹' {P:Mat33|P∈OmegaUnion ∧ collarSection p P=0}:=by
      ext R
      constructor
      · intro h; exact ⟨R.property,h⟩
      · intro h; exact h.2
  have hFin:({R:FlatActualUnionPoint|collarSection p R.val=0}:Set FlatActualUnionPoint).Finite:=by
    rw [hsub]
    exact Set.Finite.preimage Subtype.val_injective.injOn hF
  refine ⟨p,hp,hi,ho,hFin,?_⟩
  intro R hz
  have hfix:matVec33 R.val p=p:=((collarSection_zero_iff hp (OmegaUnion_subset_Gr8 R.property)).1).mp hz
  have hind (s:Rank32.Shape) (u:GatePoint25) (hu:normProj25 s u=R.val):AlgebraicIndependent ℚ u:=
    norm_params_independent_of_fix s u hi (hu.symm ▸ hfix)
  have hrepresentation:∃ (s:Rank32.Shape) (u:GatePoint25),normProj25 s u=R.val:=by
    have hr:R.val∈OmegaA∪OmegaB∪OmegaC:=R.property
    rcases hr with (ha|hb)|hc
    · obtain ⟨u,hu⟩:=actualSpaces_subset_range_normProj25 .square16 (hAactual R.val ha hz)
      exact ⟨.square16,u,hu⟩
    · obtain ⟨u,hu⟩:=actualSpaces_subset_range_normProj25 .product20 (hBactual R.val hb hz)
      exact ⟨.product20,u,hu⟩
    · obtain ⟨u,hu⟩:=actualSpaces_subset_range_normProj25 .product24 (hCactual R.val hc hz)
      exact ⟨.product24,u,hu⟩
  obtain ⟨s,u,hu⟩:=hrepresentation
  have hz':collarSection p (normProj25 s u)=0:=by rw [hu];exact hz
  have hr:= (normResidual25_collar_iff s p u hp).mpr hz'
  exact ⟨⟨s,u,hu,hind s u hu,hr,normResidual25_transverse s p u hi hr⟩,hind⟩

#print axioms actual_collar_generic_union
end
end MultiplicationBudget.DropUnion

end PhysicalPart8
