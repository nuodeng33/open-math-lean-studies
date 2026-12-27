module
public import Ch4Geom.M004
public import DropUnion.SemiDimensionBound
public import Ch4Geom.M001
public import Ch4Geom.M003

-- Source DropUnion.BFifthRecovery
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def bSmall (u : Fin 25→ℝ) (a b c : ℝ) : ℝ[X] := C a*X+C b*(X*X)+C c*nb u 3

def bL5 (u : Fin 25→ℝ) : ℝ[X] := bSmall u (u 9) (u 10) (u 11)
def bPsi5 (u : Fin 25→ℝ) : ℝ[X] := bSmall u (u 12) (u 13) (u 14)

lemma bPrefix_basis_mem (u : Fin 25→ℝ) (k : ℕ) (j : Fin 8) (hj : j.val < k) : nb u j ∈ normPrefixSpan .product20 u k :=
  Submodule.subset_span ⟨j,hj,rfl⟩

lemma bPrefix_mono (u : Fin 25→ℝ) {a b : ℕ} (h : a≤b) : normPrefixSpan .product20 u a ≤ normPrefixSpan .product20 u b := by
  apply Submodule.span_le.mpr
  rintro P ⟨j,hj,rfl⟩
  exact bPrefix_basis_mem u b j (hj.trans_le h)

lemma bSmall_mem (u : Fin 25→ℝ) (a b c : ℝ) : bSmall u a b c ∈ normPrefixSpan .product20 u 4 := by
  unfold bSmall
  simp only [←smul_eq_C_mul]
  exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (bPrefix_basis_mem u 4 1 (by decide))) (Submodule.smul_mem _ _ (bPrefix_basis_mem u 4 2 (by decide)))) (Submodule.smul_mem _ _ (bPrefix_basis_mem u 4 3 (by decide)))

lemma bFifth_factor (u : Fin 25→ℝ) : nb u 6=(nb u 4+bL5 u)*(nb u 5+bPsi5 u+C (u 15)*nb u 4) := by
  change ((nb u 4+C (u 9)*X+C (u 10)*(X*X)+C (u 11)*nb u 3)*(nb u 5+C (u 12)*X+C (u 13)*(X*X)+C (u 14)*nb u 3+C (u 15)*nb u 4)) = _
  unfold bL5 bPsi5 bSmall
  ring

lemma bPrefix9_polys (u v : Fin 25→ℝ) (h : ∀ j : Fin 25,j.val < 9 → u j=v j) :
    nb u 3=nb v 3 ∧ nb u 4=nb v 4 ∧ nb u 5=nb v 5 := by
  have hB : nb u 3=nb v 3 := by change X^4+C (u 0)*X^3=X^4+C (v 0)*X^3; rw [h 0 (by decide)]
  have hH : nb u 4=nb v 4 := by
    change nb u 3*nb u 3+C (u 1)*((X*X)*nb u 3)+C (u 2)*(X*nb u 3)+C (u 3)*X^3 = nb v 3*nb v 3+C (v 1)*((X*X)*nb v 3)+C (v 2)*(X*nb v 3)+C (v 3)*X^3
    rw [hB,h 1 (by decide),h 2 (by decide),h 3 (by decide)]
  have hT : nb u 5=nb v 5 := by
    rw [bD_factor,bD_factor]
    unfold bDLeft bDRightLow
    rw [hB,hH,h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),h 8 (by decide)]
  exact ⟨hB,hH,hT⟩

theorem b_fifth_high_recover (u v : Fin 25→ℝ) (he : normProj25 .product20 u=normProj25 .product20 v)
    (hi : AlgebraicIndependent ℚ u) (h9 : ∀ j : Fin 25,j.val < 9 → u j=v j) :
    u 9=v 9 ∧ u 10=v 10 ∧ u 11=v 11 ∧ u 15=v 15 := by
  obtain ⟨hB,hH,hT⟩ := bPrefix9_polys u v h9
  let H := nb u 4
  let T := nb u 5
  let L := bL5 u
  let Lv := bSmall u (v 9) (v 10) (v 11)
  let ψ := bPsi5 u
  let ψv := bSmall u (v 12) (v 13) (v 14)
  let Q := H*(ψv-ψ+C (v 15)*Lv-C (u 15)*L)+(Lv*ψv-L*ψ)
  have hLv : bL5 v=Lv := by dsimp [bL5,bSmall,Lv]; rw [←hB]
  have hψv : bPsi5 v=ψv := by dsimp [bPsi5,bSmall,ψv]; rw [←hB]
  have hdiff : nb v 6-nb u 6 =
      C (v 11-u 11)*(T*nb u 3)+C (v 10-u 10)*(T*(X*X))+C (v 9-u 9)*(T*X)+C (v 15-u 15)*(H*H)+Q := by
    rw [bFifth_factor,bFifth_factor,hLv,hψv,←hH,←hT]
    dsimp [Q,H,T,L,Lv,ψ,ψv,bL5,bPsi5,bSmall]
    simp only [map_sub]
    ring
  have hL : L ∈ normPrefixSpan .product20 u 4 := bSmall_mem u _ _ _
  have hLv' : Lv ∈ normPrefixSpan .product20 u 4 := bSmall_mem u _ _ _
  have hψ : ψ ∈ normPrefixSpan .product20 u 4 := bSmall_mem u _ _ _
  have hψv' : ψv ∈ normPrefixSpan .product20 u 4 := bSmall_mem u _ _ _
  have hH' : H ∈ normPrefixSpan .product20 u 5 := bPrefix_basis_mem u 5 4 (by decide)
  have hQ : Q ∈ bRankLowSpan .mHigh u := by
    dsimp only [Q]
    apply Submodule.add_mem _
    · apply b_mHigh_prefix_products u hH'
      simp only [←smul_eq_C_mul]
      exact Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.sub_mem _ hψv' hψ) (Submodule.smul_mem _ _ hLv')) (Submodule.smul_mem _ _ hL)
    · exact Submodule.sub_mem _ (b_mHigh_prefix_products u (bPrefix_mono u (by decide : 4≤5) hLv') hψv') (b_mHigh_prefix_products u (bPrefix_mono u (by decide : 4≤5) hL) hψ)
  have hmem := b_mHigh_prefix_mem u (normProj_eq_sub_mem_prefix .product20 u v he 6)
  rw [hdiff] at hmem
  have hhigh := Submodule.sub_mem (bRankLowSpan .mHigh u) hmem hQ
  rw [add_sub_cancel_right] at hhigh
  let c : Fin BTest.mHigh.high→ℝ := fun j=>match j.val with | 0=>v 11-u 11 | 1=>v 10-u 10 | 2=>v 9-u 9 | _=>v 15-u 15
  have hsum : (∑ j : Fin BTest.mHigh.high,c j • bRankHigh .mHigh u j) ∈ bRankLowSpan .mHigh u := by
    change (∑ j : Fin 4,c j • bRankHigh .mHigh u j) ∈ _
    rw [Fin.sum_univ_four]
    change (v 11-u 11) • (T*nb u 3)+(v 10-u 10) • (T*(X*X))+(v 9-u 9) • (T*X)+(v 15-u 15) • (H*H) ∈ _
    simpa only [smul_eq_C_mul] using hhigh
  have hc := bRank_high_zero .mHigh u hi c hsum
  have h11 := congrFun hc ⟨0,by decide⟩
  have h10 := congrFun hc ⟨1,by decide⟩
  have h9' := congrFun hc ⟨2,by decide⟩
  have h15 := congrFun hc ⟨3,by decide⟩
  change v 11-u 11=0 at h11
  change v 10-u 10=0 at h10
  change v 9-u 9=0 at h9'
  change v 15-u 15=0 at h15
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem b_fifth_recover (u v : Fin 25→ℝ) (he : normProj25 .product20 u=normProj25 .product20 v)
    (hi : AlgebraicIndependent ℚ u) : ∀ j : Fin 25,j.val < 16 → u j=v j := by
  have h9 := b_dodecic_recover u v he hi
  obtain ⟨hB,hH,hT⟩ := bPrefix9_polys u v h9
  obtain ⟨h9',h10,h11,h15⟩ := b_fifth_high_recover u v he hi h9
  let L := nb u 4+bL5 u
  have hL : bL5 u=bL5 v := by unfold bL5 bSmall; rw [hB,h9',h10,h11]
  have hdiff : nb v 6-nb u 6=L*(C (v 12-u 12)*X+C (v 13-u 13)*(X*X)+C (v 14-u 14)*nb u 3) := by
    rw [bFifth_factor,bFifth_factor,←hL,←hH,←hT,←h15]
    dsimp [L,bPsi5,bSmall]
    rw [←hB]
    simp only [map_sub]
    ring
  have hspan : normPrefixSpan .product20 u 6 ≤ bRankLowSpan .mLow u := by
    apply Submodule.span_le.mpr
    rintro P ⟨j,hj,rfl⟩
    fin_cases j
    · exact Submodule.subset_span ⟨⟨0,by decide⟩,by change nb u 0=nb u 0;rfl⟩
    · exact Submodule.subset_span ⟨⟨1,by decide⟩,by change nb u 1=nb u 1;rfl⟩
    · exact Submodule.subset_span ⟨⟨2,by decide⟩,by change nb u 2=nb u 2;rfl⟩
    · exact Submodule.subset_span ⟨⟨3,by decide⟩,by change nb u 3=nb u 3;rfl⟩
    · exact Submodule.subset_span ⟨⟨4,by decide⟩,by change nb u 4=nb u 4;rfl⟩
    · exact Submodule.subset_span ⟨⟨5,by decide⟩,by change nb u 5=nb u 5;rfl⟩
    · norm_num at hj
    · norm_num at hj
  let c : Fin BTest.mLow.high→ℝ := fun j=>match j.val with | 0=>v 12-u 12 | 1=>v 13-u 13 | _=>v 14-u 14
  have hsum : (∑ j : Fin BTest.mLow.high,c j • bRankHigh .mLow u j) ∈ bRankLowSpan .mLow u := by
    have h := hspan (normProj_eq_sub_mem_prefix .product20 u v he 6)
    rw [hdiff] at h
    change (∑ j : Fin 3,c j • bRankHigh .mLow u j) ∈ bRankLowSpan .mLow u
    rw [Fin.sum_univ_three]
    let L' := nb u 4+C (u 9)*X+C (u 10)*(X*X)+C (u 11)*nb u 3
    change (v 12-u 12) • (L'*X)+(v 13-u 13) • (L'*(X*X))+(v 14-u 14) • (L'*nb u 3) ∈ bRankLowSpan .mLow u
    have hl' : L'=L := by dsimp [L',L,bL5,bSmall]; ring
    rw [hl']
    have heq : (v 12-u 12) • (L*X)+(v 13-u 13) • (L*(X*X))+(v 14-u 14) • (L*nb u 3) = L*(C (v 12-u 12)*X+C (v 13-u 13)*(X*X)+C (v 14-u 14)*nb u 3) := by simp only [smul_eq_C_mul]; ring
    rwa [heq]
  have hc := bRank_high_zero .mLow u hi c hsum
  have h12 := congrFun hc ⟨0,by decide⟩
  have h13 := congrFun hc ⟨1,by decide⟩
  have h14 := congrFun hc ⟨2,by decide⟩
  change v 12-u 12=0 at h12
  change v 13-u 13=0 at h13
  change v 14-u 14=0 at h14
  intro j hj
  fin_cases j
  · exact h9 0 (by decide)
  · exact h9 1 (by decide)
  · exact h9 2 (by decide)
  · exact h9 3 (by decide)
  · exact h9 4 (by decide)
  · exact h9 5 (by decide)
  · exact h9 6 (by decide)
  · exact h9 7 (by decide)
  · exact h9 8 (by decide)
  · exact h9'
  · exact h10
  · exact h11
  · change u 12=v 12; linarith
  · change u 13=v 13; linarith
  · change u 14=v 14; linarith
  · exact h15
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj

#print axioms b_fifth_recover
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.FrontierAndGenericZeros
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section

/-- The genuine closure frontier is relatively thin, for an arbitrary topological space. -/
theorem thin_closure_diff_self {X : Type*} [TopologicalSpace X] (A : Set X) :
    Thin (closure A \ A) (closure A) := by
  intro x hx hn
  obtain ⟨U, hU, hxU, hsub⟩ := mem_nhdsWithin.mp hn
  obtain ⟨y, hyU, hyA⟩ := mem_closure_iff.mp hx.1 U hU hxU
  exact (hsub ⟨hyU, subset_closure hyA⟩).2 hyA

/-- A semialgebraic family of dimension at most 25 has frontier of dimension at most 24. -/
theorem dimension_frontier_le_24 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {A : Set E} (ha : Semi (fun x => x ∈ A))
    (hdim : dimension (closure A) ≤ 25) : dimension (closure A \ A) ≤ 24 := by
  rcases (closure A \ A).eq_empty_or_nonempty with he | hne
  · rw [he, dimension_empty]; omega
  · have hs : Semi (fun x => x ∈ closure A) := semi_closure ha
    have ht : Semi (fun x => x ∈ closure A \ A) := hs.and ha.neg
    have htlt := dimension_drop hs ht Set.sdiff_subset hne (thin_closure_diff_self A)
    omega

/-- The exceptional frontier in the actual A/B/C compactification. -/
def actualFrontierUnion : Set Mat33 :=
  (OmegaA \ ActualSpacesA) ∪ (OmegaB \ ActualSpacesB) ∪ (OmegaC \ ActualSpacesC)

theorem actual_frontier_dimensions :
    dimension (OmegaA \ ActualSpacesA) ≤ 24 ∧
    dimension (OmegaB \ ActualSpacesB) ≤ 24 ∧
    dimension (OmegaC \ ActualSpacesC) ≤ 24 := by
  obtain ⟨_, _, _, hA, hB, hC, _⟩ := dimension_Omega_le_25
  exact ⟨dimension_frontier_le_24 semi_ActualSpacesA hA,
    dimension_frontier_le_24 semi_ActualSpacesB hB,
    dimension_frontier_le_24 semi_ActualSpacesC hC⟩

theorem actual_frontier_union_semi : Semi (fun P => P ∈ actualFrontierUnion) :=
  ((semi_OmegaA.and semi_ActualSpacesA.neg).or (semi_OmegaB.and semi_ActualSpacesB.neg)).or
    (semi_OmegaC.and semi_ActualSpacesC.neg)

theorem actual_frontier_union_dim : dimension actualFrontierUnion ≤ 24 := by
  obtain ⟨hA,hB,hC⟩ := actual_frontier_dimensions
  exact dimension_union_le ((semi_OmegaA.and semi_ActualSpacesA.neg).or
    (semi_OmegaB.and semi_ActualSpacesB.neg))
    (dimension_union_le (semi_OmegaA.and semi_ActualSpacesA.neg) hA hB) hC

theorem actual_frontier_union_gr : actualFrontierUnion ⊆ Gr8 := by
  intro P hP
  rcases hP with (hA|hB)|hC
  · exact OmegaA_subset_Gr8 hA.1
  · exact OmegaB_subset_Gr8 hB.1
  · exact OmegaC_subset_Gr8 hC.1

/-- A genuine independent positive-leading target avoiding all three actual frontiers at once. -/
theorem actual_frontier_generic_target :
    interior (closure (outputCone actualFrontierUnion)) = ∅ ∧
    ∃ p : E32, 0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone actualFrontierUnion) ∧
      (∀ P ∈ OmegaA, collarSection p P = 0 → P ∈ ActualSpacesA) ∧
      (∀ P ∈ OmegaB, collarSection p P = 0 → P ∈ ActualSpacesB) ∧
      (∀ P ∈ OmegaC, collarSection p P = 0 → P ∈ ActualSpacesC) := by
  obtain ⟨hi,p,hp,hind,hout,_,hzero⟩ := exists_independent_target_avoiding_dim24
    actual_frontier_union_gr actual_frontier_union_semi actual_frontier_union_dim
  refine ⟨hi,p,hp,hind,hout,?_,?_,?_⟩
  · intro P hP hz
    by_contra hnot
    exact hzero P (Or.inl (Or.inl ⟨hP,hnot⟩)) hz
  · intro P hP hz
    by_contra hnot
    exact hzero P (Or.inl (Or.inr ⟨hP,hnot⟩)) hz
  · intro P hP hz
    by_contra hnot
    exact hzero P (Or.inr ⟨hP,hnot⟩) hz

#print axioms thin_closure_diff_self
#print axioms actual_frontier_dimensions
#print axioms actual_frontier_generic_target
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.GenericCompactZeros
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Topology
noncomputable section

/-- A single genuine independent positive-leading target has finite zero sets in each original compactified final-space family, with every zero in the actual charts. -/
theorem actual_generic_compact_zeros :
    ∃ p : E32, 0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone actualFrontierUnion) ∧
      ({P : Mat33 | P ∈ OmegaA ∧ collarSection p P = 0}).Finite ∧
      ({P : Mat33 | P ∈ OmegaB ∧ collarSection p P = 0}).Finite ∧
      ({P : Mat33 | P ∈ OmegaC ∧ collarSection p P = 0}).Finite ∧
      (∀ P ∈ OmegaA, collarSection p P = 0 → P ∈ ActualSpacesA) ∧
      (∀ P ∈ OmegaB, collarSection p P = 0 → P ∈ ActualSpacesB) ∧
      (∀ P ∈ OmegaC, collarSection p P = 0 → P ∈ ActualSpacesC) := by
  obtain ⟨_,p,hp,hi,hout,hA,hB,hC⟩ := actual_frontier_generic_target
  refine ⟨p,hp,hi,hout,?_,?_,?_,hA,hB,hC⟩
  · apply (finite_actual_collar_zeros .square16 hp hi).subset
    intro P hP
    exact ⟨hA P hP.1 hP.2,hP.2⟩
  · apply (finite_actual_collar_zeros .product20 hp hi).subset
    intro P hP
    exact ⟨hB P hP.1 hP.2,hP.2⟩
  · apply (finite_actual_collar_zeros .product24 hp hi).subset
    intro P hP
    exact ⟨hC P hP.1 hP.2,hP.2⟩

#print axioms actual_generic_compact_zeros
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.BSixthRecovery
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def bW6 (u : Fin 25→ℝ) : ℝ[X] := bSmall u (u 16) (u 17) (u 18)+C (u 19)*nb u 4
def bU6 (u : Fin 25→ℝ) : ℝ[X] := bSmall u (u 20) (u 21) (u 22)+C (u 23)*nb u 4+C (u 24)*nb u 5

lemma bSixth_factor (u : Fin 25→ℝ) : nb u 7=(nb u 5+bW6 u)*(nb u 6+bU6 u) := by
  change (nb u 5+C (u 16)*X+C (u 17)*(X*X)+C (u 18)*nb u 3+C (u 19)*nb u 4)*(nb u 6+C (u 20)*X+C (u 21)*(X*X)+C (u 22)*nb u 3+C (u 23)*nb u 4+C (u 24)*nb u 5)=_
  unfold bW6 bU6 bSmall
  ring

lemma bPrefix16_polys (u v : Fin 25→ℝ) (h : ∀ j : Fin 25,j.val < 16 → u j=v j) :
    nb u 3=nb v 3 ∧ nb u 4=nb v 4 ∧ nb u 5=nb v 5 ∧ nb u 6=nb v 6 := by
  obtain ⟨hB,hH,hT⟩ := bPrefix9_polys u v (fun j hj=>h j (by omega))
  have hM : nb u 6=nb v 6 := by
    rw [bFifth_factor,bFifth_factor]
    unfold bL5 bPsi5 bSmall
    rw [hB,hH,hT,h 9 (by decide),h 10 (by decide),h 11 (by decide),h 12 (by decide),h 13 (by decide),h 14 (by decide),h 15 (by decide)]
  exact ⟨hB,hH,hT,hM⟩

lemma bW6_mem_aux (u : Fin 25→ℝ) (a b c d : ℝ) : bSmall u a b c+C d*nb u 4 ∈ normPrefixSpan .product20 u 5 := by
  rw [←smul_eq_C_mul]
  exact Submodule.add_mem _ (bPrefix_mono u (by decide : 4≤5) (bSmall_mem u a b c)) (Submodule.smul_mem _ _ (bPrefix_basis_mem u 5 4 (by decide)))

lemma bU6_mem_aux (u : Fin 25→ℝ) (a b c d e : ℝ) : bSmall u a b c+C d*nb u 4+C e*nb u 5 ∈ normPrefixSpan .product20 u 6 := by
  have hs : C e*nb u 5 ∈ normPrefixSpan .product20 u 6 := by
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (bPrefix_basis_mem u 6 5 (by decide))
  exact Submodule.add_mem _ (bPrefix_mono u (by decide : 5≤6) (bW6_mem_aux u a b c d)) hs

lemma bM_mem_V2 (u : Fin 25→ℝ) : nb u 6 ∈ bRankLowSpan .fW u := by
  rw [bFifth_factor]
  apply bV2_prefix_products
  · exact Submodule.add_mem _ (bPrefix_basis_mem u 6 4 (by decide)) (bPrefix_mono u (by decide : 4≤6) (bSmall_mem u _ _ _))
  · exact Submodule.add_mem _ (Submodule.add_mem _ (bPrefix_basis_mem u 6 5 (by decide)) (bPrefix_mono u (by decide : 4≤6) (bSmall_mem u _ _ _))) (by rw [←smul_eq_C_mul]; exact Submodule.smul_mem _ _ (bPrefix_basis_mem u 6 4 (by decide)))

lemma bPrefix7_to_V2 (u : Fin 25→ℝ) : normPrefixSpan .product20 u 7 ≤ bRankLowSpan .fW u := by
  apply Submodule.span_le.mpr
  rintro P ⟨j,hj,rfl⟩
  fin_cases j
  · exact Submodule.subset_span ⟨⟨0,by decide⟩,rfl⟩
  · exact Submodule.subset_span ⟨⟨1,by decide⟩,rfl⟩
  · exact Submodule.subset_span ⟨⟨2,by decide⟩,rfl⟩
  · exact Submodule.subset_span ⟨⟨3,by decide⟩,rfl⟩
  · exact Submodule.subset_span ⟨⟨4,by decide⟩,rfl⟩
  · exact Submodule.subset_span ⟨⟨5,by decide⟩,rfl⟩
  · exact bM_mem_V2 u
  · norm_num at hj

theorem b_sixth_w_recover (u v : Fin 25→ℝ) (he : normProj25 .product20 u=normProj25 .product20 v)
    (hi : AlgebraicIndependent ℚ u) (h16 : ∀ j : Fin 25,j.val < 16 → u j=v j) :
    u 16=v 16 ∧ u 17=v 17 ∧ u 18=v 18 ∧ u 19=v 19 := by
  obtain ⟨hB,hH,hT,hM⟩ := bPrefix16_polys u v h16
  let T := nb u 5
  let M := nb u 6
  let W := bW6 u
  let Wv := bSmall u (v 16) (v 17) (v 18)+C (v 19)*nb u 4
  let U := bU6 u
  let Uv := bSmall u (v 20) (v 21) (v 22)+C (v 23)*nb u 4+C (v 24)*nb u 5
  let Q := (T+Wv)*Uv-(T+W)*U
  have hWv : bW6 v=Wv := by dsimp [bW6,Wv,bSmall]; rw [←hB,←hH]
  have hUv : bU6 v=Uv := by dsimp [bU6,Uv,bSmall]; rw [←hB,←hH,←hT]
  have hd : nb v 7-nb u 7 = C (v 16-u 16)*(M*X)+C (v 17-u 17)*(M*(X*X))+C (v 18-u 18)*(M*nb u 3)+C (v 19-u 19)*(M*nb u 4)+Q := by
    rw [bSixth_factor,bSixth_factor,hWv,hUv,←hT,←hM]
    dsimp [Q,T,M,W,Wv,U,Uv,bW6,bU6,bSmall]
    simp only [map_sub]
    ring
  have hw : W ∈ normPrefixSpan .product20 u 5 := bW6_mem_aux u _ _ _ _
  have hwv : Wv ∈ normPrefixSpan .product20 u 5 := bW6_mem_aux u _ _ _ _
  have hu : U ∈ normPrefixSpan .product20 u 6 := bU6_mem_aux u _ _ _ _ _
  have huv : Uv ∈ normPrefixSpan .product20 u 6 := bU6_mem_aux u _ _ _ _ _
  have ht : T ∈ normPrefixSpan .product20 u 6 := bPrefix_basis_mem u 6 5 (by decide)
  have hQ : Q ∈ bRankLowSpan .fW u := Submodule.sub_mem _
    (bV2_prefix_products u (Submodule.add_mem _ ht (bPrefix_mono u (by decide : 5≤6) hwv)) huv)
    (bV2_prefix_products u (Submodule.add_mem _ ht (bPrefix_mono u (by decide : 5≤6) hw)) hu)
  have hmem := bPrefix7_to_V2 u (normProj_eq_sub_mem_prefix .product20 u v he 7)
  rw [hd] at hmem
  have hh := Submodule.sub_mem (bRankLowSpan .fW u) hmem hQ
  rw [add_sub_cancel_right] at hh
  let c : Fin BTest.fW.high→ℝ := fun j=>match j.val with | 0=>v 16-u 16 | 1=>v 17-u 17 | 2=>v 18-u 18 | _=>v 19-u 19
  have hsum : (∑ j : Fin BTest.fW.high,c j • bRankHigh .fW u j) ∈ bRankLowSpan .fW u := by
    change (∑ j : Fin 4,c j • bRankHigh .fW u j) ∈ bRankLowSpan .fW u
    rw [Fin.sum_univ_four]
    change (v 16-u 16) • (M*X)+(v 17-u 17) • (M*(X*X))+(v 18-u 18) • (M*nb u 3)+(v 19-u 19) • (M*nb u 4) ∈ bRankLowSpan .fW u
    simpa only [smul_eq_C_mul] using hh
  have hc := bRank_high_zero .fW u hi c hsum
  have h16' := congrFun hc ⟨0,by decide⟩
  have h17 := congrFun hc ⟨1,by decide⟩
  have h18 := congrFun hc ⟨2,by decide⟩
  have h19 := congrFun hc ⟨3,by decide⟩
  change v 16-u 16=0 at h16'
  change v 17-u 17=0 at h17
  change v 18-u 18=0 at h18
  change v 19-u 19=0 at h19
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem b_norm_projector_generic_injective (u v : Fin 25→ℝ) (he : normProj25 .product20 u=normProj25 .product20 v)
    (hi : AlgebraicIndependent ℚ u) : u=v := by
  have h16 := b_fifth_recover u v he hi
  obtain ⟨hB,hH,hT,hM⟩ := bPrefix16_polys u v h16
  obtain ⟨h16',h17,h18,h19⟩ := b_sixth_w_recover u v he hi h16
  let L := nb u 5+bW6 u
  have hW : bW6 u=bW6 v := by unfold bW6 bSmall; rw [hB,hH,h16',h17,h18,h19]
  have hd : nb v 7-nb u 7=L*(C (v 20-u 20)*X+C (v 21-u 21)*(X*X)+C (v 22-u 22)*nb u 3+C (v 23-u 23)*nb u 4+C (v 24-u 24)*nb u 5) := by
    rw [bSixth_factor,bSixth_factor,←hW,←hT,←hM]
    dsimp [L,bU6,bSmall]
    rw [←hB,←hH,←hT]
    simp only [map_sub]
    ring
  have hspan : normPrefixSpan .product20 u 7 ≤ bRankLowSpan .fU u := by
    apply Submodule.span_le.mpr
    rintro P ⟨j,hj,rfl⟩
    fin_cases j
    · exact Submodule.subset_span ⟨⟨0,by decide⟩,by change nb u 0=nb u 0;rfl⟩
    · exact Submodule.subset_span ⟨⟨1,by decide⟩,by change nb u 1=nb u 1;rfl⟩
    · exact Submodule.subset_span ⟨⟨2,by decide⟩,by change nb u 2=nb u 2;rfl⟩
    · exact Submodule.subset_span ⟨⟨3,by decide⟩,by change nb u 3=nb u 3;rfl⟩
    · exact Submodule.subset_span ⟨⟨4,by decide⟩,by change nb u 4=nb u 4;rfl⟩
    · exact Submodule.subset_span ⟨⟨5,by decide⟩,by change nb u 5=nb u 5;rfl⟩
    · exact Submodule.subset_span ⟨⟨6,by decide⟩,by change nb u 6=nb u 6;rfl⟩
    · norm_num at hj
  let c : Fin BTest.fU.high→ℝ := fun j=>match j.val with | 0=>v 20-u 20 | 1=>v 21-u 21 | 2=>v 22-u 22 | 3=>v 23-u 23 | _=>v 24-u 24
  have hsum : (∑ j : Fin BTest.fU.high,c j • bRankHigh .fU u j) ∈ bRankLowSpan .fU u := by
    have h := hspan (normProj_eq_sub_mem_prefix .product20 u v he 7)
    rw [hd] at h
    change (∑ j : Fin 5,c j • bRankHigh .fU u j) ∈ bRankLowSpan .fU u
    rw [Fin.sum_univ_five]
    let L' := nb u 5+C (u 16)*X+C (u 17)*(X*X)+C (u 18)*nb u 3+C (u 19)*nb u 4
    change (v 20-u 20) • (L'*X)+(v 21-u 21) • (L'*(X*X))+(v 22-u 22) • (L'*nb u 3)+(v 23-u 23) • (L'*nb u 4)+(v 24-u 24) • (L'*nb u 5) ∈ bRankLowSpan .fU u
    have hl' : L'=L := by dsimp [L',L,bW6,bSmall]; ring
    rw [hl']
    have hEq : (v 20-u 20) • (L*X)+(v 21-u 21) • (L*(X*X))+(v 22-u 22) • (L*nb u 3)+(v 23-u 23) • (L*nb u 4)+(v 24-u 24) • (L*nb u 5) = L*(C (v 20-u 20)*X+C (v 21-u 21)*(X*X)+C (v 22-u 22)*nb u 3+C (v 23-u 23)*nb u 4+C (v 24-u 24)*nb u 5) := by simp only [smul_eq_C_mul]; ring
    rwa [hEq]
  have hc := bRank_high_zero .fU u hi c hsum
  have h20 := congrFun hc ⟨0,by decide⟩
  change v 20-u 20=0 at h20
  have h21 := congrFun hc ⟨1,by decide⟩
  change v 21-u 21=0 at h21
  have h22 := congrFun hc ⟨2,by decide⟩
  change v 22-u 22=0 at h22
  have h23 := congrFun hc ⟨3,by decide⟩
  change v 23-u 23=0 at h23
  have h24 := congrFun hc ⟨4,by decide⟩
  change v 24-u 24=0 at h24
  funext j
  fin_cases j
  · exact h16 0 (by decide)
  · exact h16 1 (by decide)
  · exact h16 2 (by decide)
  · exact h16 3 (by decide)
  · exact h16 4 (by decide)
  · exact h16 5 (by decide)
  · exact h16 6 (by decide)
  · exact h16 7 (by decide)
  · exact h16 8 (by decide)
  · exact h16 9 (by decide)
  · exact h16 10 (by decide)
  · exact h16 11 (by decide)
  · exact h16 12 (by decide)
  · exact h16 13 (by decide)
  · exact h16 14 (by decide)
  · exact h16 15 (by decide)
  · exact h16'
  · exact h17
  · exact h18
  · exact h19
  · change u 20=v 20; linarith
  · change u 21=v 21; linarith
  · change u 22=v 22; linarith
  · change u 23=v 23; linarith
  · change u 24=v 24; linarith

/-- The generic original ordered B fiber has no repeated projector representations. -/
theorem orderedB_fiber_proj_injective {p : E32} (hp : 0<p (Fin.last 32)) (hi : AlgebraicIndependent ℚ p) :
    Function.Injective (fun w : ReflectionB.Fiber p=>orderedBProj w.val) := by
  intro w z he
  have hw := (orderedB_fiber_hits_ActualSpacesB hp hi).2 w
  have hfix : matVec33 (normProj25 .product20 (orderedBParam25 w.val)) p=p := by
    change matVec33 (normProj25 .product20 (reparam35To25 .product20 (OrderedB.coefficients w.val 0 1))) p=p
    rw [←orderedBProj_norm]; exact hw.2.1
  have hind := norm_params_independent_of_fix .product20 (orderedBParam25 w.val) hi hfix
  change orderedBProj w.val=orderedBProj z.val at he
  rw [orderedBProj_norm,orderedBProj_norm] at he
  exact orderedB_fiber_eq_of_param25 w z (b_norm_projector_generic_injective _ _ he hind)

/-- At a generic target avoiding the actual B frontier, the original real ordered fiber counts actual compact B zero projectors exactly once. -/
theorem orderedB_compact_zero_equiv {p : E32} (hp : 0<p (Fin.last 32)) (hi : AlgebraicIndependent ℚ p)
    (hfront : ∀ P∈OmegaB,collarSection p P=0→P∈ActualSpacesB) :
    Nonempty (ReflectionB.Fiber p ≃ {P : Mat33 // P∈OmegaB ∧ collarSection p P=0}) := by
  let f (w : ReflectionB.Fiber p) : {P : Mat33 // P∈OmegaB ∧ collarSection p P=0} :=
    ⟨orderedBProj w.val,subset_closure ((orderedB_fiber_hits_ActualSpacesB hp hi).2 w).1,((orderedB_fiber_hits_ActualSpacesB hp hi).2 w).2.2⟩
  apply Nonempty.intro (Equiv.ofBijective f ⟨?_,?_⟩)
  · intro w z h
    exact orderedB_fiber_proj_injective hp hi (congrArg Subtype.val h)
  · intro P
    obtain ⟨w,hw⟩ := orderedB_fiber_collar_surj hp P.val (hfront P.val P.property.1 P.property.2) P.property.2
    exact ⟨w,Subtype.ext hw⟩

theorem orderedB_actual_compact_parity {p : E32} (hp : 0<p (Fin.last 32)) (hi : AlgebraicIndependent ℚ p)
    (hfront : ∀ P∈OmegaB,collarSection p P=0→P∈ActualSpacesB) :
    Even (Nat.card {P : Mat33 // P∈OmegaB ∧ collarSection p P=0}) ↔ Even OrderedB.N := by
  obtain ⟨e⟩ := orderedB_compact_zero_equiv hp hi hfront
  rw [←Nat.card_congr e]
  exact ReflectionB.real_even_iff hi

#print axioms b_norm_projector_generic_injective
#print axioms orderedB_fiber_proj_injective
#print axioms orderedB_actual_compact_parity
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source DropUnion.BGenericCompactParity
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set
noncomputable section

/-- A single actual generic target works for all three compactifications, and counts each original
ordered B fiber point exactly once as an actual compact B collar zero. No parity value is asserted. -/
theorem actual_generic_compact_parity_target :
    ∃ p : E32, 0 < p (Fin.last 32) ∧ AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone actualFrontierUnion) ∧
      ({P : Mat33 | P ∈ OmegaA ∧ collarSection p P = 0}).Finite ∧
      ({P : Mat33 | P ∈ OmegaB ∧ collarSection p P = 0}).Finite ∧
      ({P : Mat33 | P ∈ OmegaC ∧ collarSection p P = 0}).Finite ∧
      (∀ P ∈ OmegaA, collarSection p P = 0 → P ∈ ActualSpacesA) ∧
      (∀ P ∈ OmegaB, collarSection p P = 0 → P ∈ ActualSpacesB) ∧
      (∀ P ∈ OmegaC, collarSection p P = 0 → P ∈ ActualSpacesC) ∧
      Nonempty (ReflectionB.Fiber p ≃ {P : Mat33 // P∈OmegaB ∧ collarSection p P=0}) ∧
      (Even (Nat.card {P : Mat33 // P∈OmegaB ∧ collarSection p P=0}) ↔ Even OrderedB.N) := by
  obtain ⟨p,hp,hi,hout,hA,hB,hC,hAact,hBact,hCact⟩ := actual_generic_compact_zeros
  exact ⟨p,hp,hi,hout,hA,hB,hC,hAact,hBact,hCact,
    orderedB_compact_zero_equiv hp hi hBact,orderedB_actual_compact_parity hp hi hBact⟩

#print axioms actual_generic_compact_parity_target
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source DropUnion.BCenteredContinuity
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact continuous coefficient transport under a real affine translation. -/
def shiftVec32 (t : ℝ) (x : E32) : E32 := polyToE32 ((vecPoly32 x).comp (X+C t))

theorem shiftVec32_formula (t : ℝ) (x : E32) (k : Fin 33) :
    shiftVec32 t x k = ∑ j : Fin 33,x j*t^(j.val-k.val)*(j.val.choose k.val : ℝ) := by
  unfold shiftVec32 vecPoly32
  change ((∑ j : Fin 33,C (x j)*X^j.val).comp (X+C t)).coeff k.val = _
  rw [Polynomial.sum_comp,coeff_sum_finset]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.mul_comp,Polynomial.C_comp,Polynomial.pow_comp,Polynomial.X_comp,coeff_C_mul,coeff_X_add_C_pow]
  ring

theorem continuous_shiftVec32 : Continuous (fun z : ℝ×E32=>shiftVec32 z.1 z.2) := by
  apply continuous_pi
  intro k
  simp only [shiftVec32_formula]
  apply continuous_finsetSum
  intro j _
  exact (((continuous_apply j).comp (continuous_snd : Continuous (Prod.snd : ℝ×E32→E32))).mul (continuous_fst.pow (j.val-k.val))).mul continuous_const

lemma shiftVec32_poly (t : ℝ) {P : ℝ[X]} (hP : HasCap 32 P) :
    shiftVec32 t (polyToE32 P) = polyToE32 (P.comp (X+C t)) := by
  rw [shiftVec32,vecPoly32_polyToE32 hP]

/-- Explicit finite real coordinates for the centered prefix. -/
def prefixCoords (p : Fin 8→ℝ) : PrefixParams := ⟨p 0,p 1,p 2,p 3,p 4,p 5,p 6,p 7⟩

def centeredHVec (p : Fin 8→ℝ) : E32 := polyToE32 (H_drop (prefixCoords p))
def centeredTVec (p : Fin 8→ℝ) : E32 := polyToE32 (T_drop (prefixCoords p))

lemma centeredHVec_formula (p : Fin 8→ℝ) (k : Fin 33) : centeredHVec p k =
    (if k.val=8 then 1 else 0)+(if k.val=6 then p 0 else 0)+(if k.val=5 then p 1 else 0)+(if k.val=3 then p 2 else 0) := by
  change (H_drop (prefixCoords p)).coeff k.val = _
  simp [H_drop,prefixCoords,coeff_X_pow,coeff_C_mul]

theorem continuous_centeredHVec : Continuous centeredHVec := by
  apply continuous_pi
  intro k
  simp only [centeredHVec_formula]
  repeat' apply Continuous.add
  all_goals split_ifs <;> first | exact continuous_const | exact continuous_apply _

lemma centeredTVec_formula (p : Fin 8→ℝ) (k : Fin 33) : centeredTVec p k =
    (if k.val=12 then 1 else 0)+(if k.val=10 then p 3 else 0)+(if k.val=9 then p 4 else 0)+
      (if k.val=7 then p 2+p 0*(p 4-p 1)+p 1*(p 3-p 0) else 0)+
      (if k.val=6 then p 5 else 0)+(if k.val=5 then p 6 else 0)+(if k.val=3 then p 7 else 0) := by
  change (T_drop (prefixCoords p)).coeff k.val = _
  simp only [T_drop,prefixCoords,PrefixParams.g,PrefixParams.delta,PrefixParams.eps,coeff_add,coeff_C_mul,coeff_X_pow]
  split_ifs <;> ring

theorem continuous_centeredTVec : Continuous centeredTVec := by
  apply continuous_pi
  intro k
  simp only [centeredTVec_formula]
  repeat' apply Continuous.add
  all_goals split_ifs <;> first | exact continuous_const | exact continuous_apply _ | exact (((continuous_apply 2).add ((continuous_apply 0).mul ((continuous_apply 4).sub (continuous_apply 1)))).add ((continuous_apply 1).mul ((continuous_apply 3).sub (continuous_apply 0))))

lemma centeredH_cap (p : PrefixParams) : HasCap 8 (H_drop p) := by
  intro k hk
  simp [H_drop,coeff_X_pow,coeff_C_mul,show k≠8 by omega,show k≠6 by omega,show k≠5 by omega,show k≠3 by omega]

lemma centeredT_cap (p : PrefixParams) : HasCap 12 (T_drop p) := by
  intro k hk
  simp [T_drop,coeff_X_pow,coeff_C_mul,show k≠12 by omega,show k≠10 by omega,show k≠9 by omega,show k≠7 by omega,show k≠6 by omega,show k≠5 by omega,show k≠3 by omega]

/-- Actual six-row annihilator expressed in the usual coefficient topology, with no division by D0. -/
def upperSixVec (p : Fin 8→ℝ) (x : E32) : Fin 6→ℝ :=
  let A := vecProd32 (centeredTVec p) (centeredTVec p)
  let B := vecProd32 (centeredTVec p) (centeredHVec p)
  fun i=> let r : Fin 33 := ⟨upperSixRows i,by fin_cases i <;> decide⟩
    x r-x 24*A r-(x 20-x 24*A 20)*B r

theorem continuous_upperSixVec : Continuous (fun z : (Fin 8→ℝ)×E32=>upperSixVec z.1 z.2) := by
  have hT := continuous_centeredTVec.comp (continuous_fst : Continuous (Prod.fst : (Fin 8→ℝ)×E32→Fin 8→ℝ))
  have hH := continuous_centeredHVec.comp (continuous_fst : Continuous (Prod.fst : (Fin 8→ℝ)×E32→Fin 8→ℝ))
  have hA := continuous_vecProd32.comp (hT.prodMk hT)
  have hB := continuous_vecProd32.comp (hT.prodMk hH)
  apply continuous_pi
  intro i
  let r : Fin 33 := ⟨upperSixRows i,by fin_cases i <;> decide⟩
  have hX (j : Fin 33) : Continuous (fun z : (Fin 8→ℝ)×E32 => z.2 j) := (continuous_apply j).comp continuous_snd
  have hAA (j : Fin 33) : Continuous (fun z : (Fin 8→ℝ)×E32=>vecProd32 (centeredTVec z.1) (centeredTVec z.1) j) := (continuous_apply j).comp hA
  have hBB (j : Fin 33) : Continuous (fun z : (Fin 8→ℝ)×E32=>vecProd32 (centeredTVec z.1) (centeredHVec z.1) j) := (continuous_apply j).comp hB
  exact ((hX r).sub ((hX 24).mul (hAA r))).sub (((hX 20).sub ((hX 24).mul (hAA 20))).mul (hBB r))

theorem upperSixVec_actual (p : Fin 8→ℝ) (x : E32) : upperSixVec p x=upperSixTest (prefixCoords p) (vecPoly32 x) := by
  have ht := hasCap_mono (by decide : 12≤32) (centeredT_cap (prefixCoords p))
  have hh := hasCap_mono (by decide : 8≤32) (centeredH_cap (prefixCoords p))
  ext i
  unfold upperSixVec centeredTVec centeredHVec
  rw [vecProd32_poly _ _ ht ht,vecProd32_poly _ _ ht hh,upperSixTest_apply,pow_two]
  let r : Fin 33 := ⟨upperSixRows i,by fin_cases i <;> decide⟩
  have h24 : (vecPoly32 x).coeff 24=x 24 := vecPoly32_coeff x (24:Fin 33)
  have h20 : (vecPoly32 x).coeff 20=x 20 := vecPoly32_coeff x (20:Fin 33)
  have hr : (vecPoly32 x).coeff (upperSixRows i)=x r := vecPoly32_coeff x r
  rw [h24,h20,hr]
  rfl

#print axioms continuous_shiftVec32
#print axioms continuous_upperSixVec
#print axioms upperSixVec_actual
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6

-- Source DropUnion.BCenteredPrefixAlgebra
section PhysicalPart7
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 1000000

def bCenter (u : Fin 25→ℝ) : ℝ := -u 0/4

def bCenteredH (u : Fin 25→ℝ) : ℝ := u 1-12*bCenter u^2
def bCenteredB (u : Fin 25→ℝ) : ℝ := 2*u 1*bCenter u+u 2-16*bCenter u^3
def bCenteredChi (u : Fin 25→ℝ) : ℝ := -20*u 1*bCenter u^3-6*u 2*bCenter u^2+u 3+96*bCenter u^5
def bCenteredH4 (u : Fin 25→ℝ) : ℝ := -5*u 1*bCenter u^2+u 2*bCenter u+30*bCenter u^4
def bCenteredH2 (u : Fin 25→ℝ) : ℝ := -25*u 1*bCenter u^4-14*u 2*bCenter u^3+3*u 3*bCenter u+100*bCenter u^6
def bCenteredH1 (u : Fin 25→ℝ) : ℝ := -14*u 1*bCenter u^5-11*u 2*bCenter u^4+3*u 3*bCenter u^2+48*bCenter u^7
def bCenteredH0 (u : Fin 25→ℝ) : ℝ := -3*u 1*bCenter u^6-3*u 2*bCenter u^5+u 3*bCenter u^3+9*bCenter u^8

def bCenterDelta (u : Fin 25→ℝ) := u 5-6*bCenter u^2
def bCenterEps (u : Fin 25→ℝ) := u 4+2*u 5*bCenter u-8*bCenter u^3
def bCenterL0 (u : Fin 25→ℝ) := u 4*bCenter u+u 5*bCenter u^2-3*bCenter u^4
def bCenterR4 (u : Fin 25→ℝ) := bCenteredH4 u+u 8
def bCenterR2 (u : Fin 25→ℝ) := bCenteredH2 u+u 7-6*u 8*bCenter u^2
def bCenterR1 (u : Fin 25→ℝ) := bCenteredH1 u+u 6+2*u 7*bCenter u-8*u 8*bCenter u^3
def bCenterR0 (u : Fin 25→ℝ) := bCenteredH0 u+u 6*bCenter u+u 7*bCenter u^2-3*u 8*bCenter u^4
def bCenterT8 (u : Fin 25→ℝ) := bCenterR4 u+bCenterDelta u*bCenteredH u+bCenterL0 u

def bCenteredPrefix (u : Fin 25→ℝ) : PrefixParams :=
  ⟨bCenteredH u,bCenteredB u,bCenteredChi u,bCenteredH u+bCenterDelta u,bCenteredB u+bCenterEps u,
    bCenterR2 u+bCenterDelta u*bCenterR4 u+bCenterEps u*bCenteredB u+bCenterL0 u*bCenteredH u-bCenterT8 u*bCenteredH u,
    bCenterR1 u+bCenterEps u*bCenterR4 u+bCenterDelta u*bCenteredChi u+bCenterL0 u*bCenteredB u-bCenterT8 u*bCenteredB u,
    bCenterDelta u*bCenterR1 u+bCenterEps u*bCenterR2 u+bCenterL0 u*bCenteredChi u-bCenterT8 u*bCenteredChi u⟩

lemma bCentered_delta (u : Fin 25→ℝ) : (bCenteredPrefix u).delta=bCenterDelta u := by simp [bCenteredPrefix,PrefixParams.delta]
lemma bCentered_eps (u : Fin 25→ℝ) : (bCenteredPrefix u).eps=bCenterEps u := by simp [bCenteredPrefix,PrefixParams.eps]

lemma bCenter_quartic (u : Fin 25→ℝ) :
    (nb u 3).comp (X+C (bCenter u)) = Q_poly-C (6*bCenter u^2)*S_poly-C (8*bCenter u^3)*X-C (3*bCenter u^4) := by
  let t := bCenter u
  have ht : u 0 = -4*t := by dsimp [t,bCenter]; ring
  change (X^4+C (u 0)*X^3).comp (X+C t) = X^4-C (6*t^2)*X^2-C (8*t^3)*X-C (3*t^4)
  rw [ht]
  simp only [add_comp,mul_comp,pow_comp,C_comp,X_comp]
  simp only [map_mul,map_pow,map_neg,map_ofNat]
  ring

lemma bCenter_octic (u : Fin 25→ℝ) :
    (nb u 4).comp (X+C (bCenter u)) = H_drop (bCenteredPrefix u)+C (bCenteredH4 u)*Q_poly+C (bCenteredH2 u)*S_poly+C (bCenteredH1 u)*X+C (bCenteredH0 u) := by
  let t := bCenter u
  change (nb u 3*nb u 3+C (u 1)*((X*X)*nb u 3)+C (u 2)*(X*nb u 3)+C (u 3)*X^3).comp (X+C t) = _
  simp only [add_comp,mul_comp,pow_comp,C_comp,X_comp]
  rw [bCenter_quartic]
  simp only [Q_poly,S_poly,H_drop,bCenteredPrefix,bCenteredH,bCenteredB,bCenteredChi,bCenteredH4,bCenteredH2,bCenteredH1,bCenteredH0,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat]
  ring

lemma bCenter_Ld (u : Fin 25→ℝ) :
    (bDLeft u).comp (X+C (bCenter u))=Q_poly+C (bCenterDelta u)*S_poly+C (bCenterEps u)*X+C (bCenterL0 u) := by
  unfold bDLeft
  simp only [add_comp,mul_comp,C_comp,X_comp]
  rw [bCenter_quartic]
  simp only [Q_poly,S_poly,bCenterDelta,bCenterEps,bCenterL0,map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

lemma bCenter_Rd (u : Fin 25→ℝ) :
    (nb u 4+bDRightLow u).comp (X+C (bCenter u))=H_drop (bCenteredPrefix u)+C (bCenterR4 u)*Q_poly+C (bCenterR2 u)*S_poly+C (bCenterR1 u)*X+C (bCenterR0 u) := by
  unfold bDRightLow
  simp only [add_comp,mul_comp,C_comp,X_comp]
  rw [bCenter_octic,bCenter_quartic]
  simp only [Q_poly,S_poly,bCenterR4,bCenterR2,bCenterR1,bCenterR0,map_add,map_sub,map_mul,map_pow,map_ofNat]
  ring

def bCenterT4 (u : Fin 25→ℝ) := bCenterR0 u+bCenterDelta u*bCenterR2 u+bCenterEps u*bCenteredChi u+bCenterL0 u*bCenterR4 u
def bCenterT2 (u : Fin 25→ℝ) := bCenterDelta u*bCenterR0 u+bCenterEps u*bCenterR1 u+bCenterL0 u*bCenterR2 u
def bCenterT1 (u : Fin 25→ℝ) := bCenterEps u*bCenterR0 u+bCenterL0 u*bCenterR1 u
def bCenterT0 (u : Fin 25→ℝ) := bCenterL0 u*bCenterR0 u

/-- Exact centered dodecic form, including the original g=χ+hε+Bδ identity, on the entire fourth-gate divisor. -/
lemma bCenter_dodecic (u : Fin 25→ℝ) :
    (nb u 5).comp (X+C (bCenter u))=T_drop (bCenteredPrefix u)+C (bCenterT8 u)*H_drop (bCenteredPrefix u)+C (bCenterT4 u)*Q_poly+C (bCenterT2 u)*S_poly+C (bCenterT1 u)*X+C (bCenterT0 u) := by
  rw [bD_factor,mul_comp,bCenter_Ld,bCenter_Rd]
  unfold T_drop
  rw [PrefixParams.g,bCentered_delta,bCentered_eps]
  -- Use the high prefix coefficients as opaque atoms; only their polynomial expressions are needed.
  simp only [H_drop,bCenteredPrefix,Q_poly,S_poly,bCenterT4,bCenterT2,bCenterT1,bCenterT0,bCenterT8,map_add,map_sub,map_mul]
  ring

#print axioms bCenter_quartic
#print axioms bCenter_octic
#print axioms bCenter_dodecic
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart7
