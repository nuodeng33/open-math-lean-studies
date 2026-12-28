import SourceDimension
import QuarterRankPhysicalFinal

/-! Use the original chart parametrizations to bound the fixed source.
The rank assumption now concerns the first 21 source variables, with
no hypothesis about independence of any output coordinates. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Set QuarterRank
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000
open Matrix
set_option maxHeartbeats 3500000
set_option maxRecDepth 26000
variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

omit [CharZero E] in
theorem large_source_impossible (z:Source E) (hi:16 ≤ trRank (firstSlots 21 z))
    (S : Set E) (hS:trRank S ≤ 15)
    (h:∀ i:Fin 31,i.val<21→z i∈IntermediateField.adjoin ℚ S) : False := by
  exact (by decide : ¬(16:ℕ∞)≤15) (hi.trans ((firstSlots_le h).trans hS))

omit [CharZero E] in
theorem short_source_impossible (z:Source E) (hi:16 ≤ trRank (firstSlots 21 z))
    (p : Fin 15 → E) (h:∀ i:Fin 31,i.val<21→z i∈IntermediateField.adjoin ℚ (range p)) :
    False := large_source_impossible z hi _ (rank_range_le p) h

omit [CharZero E] [Algebra ℚ E] in
theorem scale_slots (t : E) (z : Source E) (n : ℕ) (hn : n ≤ 21) :
    firstSlots n (oddScale t z) = firstSlots n z := by
  ext x
  constructor
  · rintro ⟨i,hi,e⟩
    refine ⟨i,hi,?_⟩
    simpa only [oddScale,ite_eq_left (lt_of_lt_of_le hi hn)] using e
  rintro ⟨i,hi,e⟩
  exact ⟨i,hi,(ite_eq_left (lt_of_lt_of_le hi hn)).trans e⟩

-- Coordinate elimination from QuarterRankSmallTwo.chartTwo_impossible.
theorem two_source (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=1)
    (hi:16 ≤ trRank (firstSlots 21 z)) : False := by
  have eqR: twoSlope z*z 17+twoConst z=0 := (twoResidual_affine z).symm.trans (twoResidual2_zero z hz h23 h24)
  by_cases hn:twoSlope z=0
  · let p:Fin 15→E := ![z 0,z 1,z 2,z 3,z 4,z 6,z 10,z 11,z 12,z 13,z 15,z 16,z 17,z 20,z 25]
    let K:=IntermediateField.adjoin ℚ (range p)
    have hm0:z 0∈K := known p 0
    have hm1:z 1∈K := known p 1
    have hm2:z 2∈K := known p 2
    have hm3:z 3∈K := known p 3
    have hm4:z 4∈K := known p 4
    have hm6:z 6∈K := known p 5
    have hm10:z 10∈K := known p 6
    have hm11:z 11∈K := known p 7
    have hm12:z 12∈K := known p 8
    have hm13:z 13∈K := known p 9
    have hm15:z 15∈K := known p 10
    have hm16:z 16∈K := known p 11
    have hm17:z 17∈K := known p 12
    have hm20:z 20∈K := known p 13
    have hm25:z 25∈K := known p 14
    have he:z 5=2*z 4-2*z 1-2*z 25 := by unfold twoSlope at hn; linear_combination -hn
    have hm5:z 5∈K := by rw [he]; exact K.sub_mem (K.sub_mem (K.mul_mem (K.natCast_mem 2) hm4) (K.mul_mem (K.natCast_mem 2) hm1)) (K.mul_mem (K.natCast_mem 2) hm25)
    have hm7:z 7∈K := by rw [twoSol7_eq z hz h23 h24];exact twoSol7_mem K z hm0 hm1 hm3 hm4 hm5 hm25
    have hm9:z 9∈K := by rw [twoSol9_eq z hz h23 h24];exact twoSol9_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm25
    have hm8:z 8∈K := by rw [twoSol8_eq z hz h23 h24];exact twoSol8_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm25
    have hm14:z 14∈K := by rw [twoSol14_eq z hz h23 h24];exact twoSol14_mem K z hm1 hm4 hm13 hm15 hm16
    have hm18:z 18∈K := by rw [twoSol18_eq z hz h23 h24];exact twoSol18_mem K z hm0 hm1 hm4 hm5 hm13 hm15 hm16 hm17 hm25
    have hm19:z 19∈K := by rw [twoSol19_eq z hz h23 h24];exact twoSol19_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm13 hm15 hm16 hm17 hm25
    apply short_source_impossible z hi p
    intro i hiv
    fin_cases i <;> first | contradiction | assumption
  · let p:Fin 15→E := ![z 0,z 1,z 2,z 3,z 4,z 5,z 6,z 10,z 11,z 12,z 13,z 15,z 16,z 20,z 25]
    let K:=IntermediateField.adjoin ℚ (range p)
    have hm0:z 0∈K := known p 0
    have hm1:z 1∈K := known p 1
    have hm2:z 2∈K := known p 2
    have hm3:z 3∈K := known p 3
    have hm4:z 4∈K := known p 4
    have hm5:z 5∈K := known p 5
    have hm6:z 6∈K := known p 6
    have hm10:z 10∈K := known p 7
    have hm11:z 11∈K := known p 8
    have hm12:z 12∈K := known p 9
    have hm13:z 13∈K := known p 10
    have hm15:z 15∈K := known p 11
    have hm16:z 16∈K := known p 12
    have hm20:z 20∈K := known p 13
    have hm25:z 25∈K := known p 14
    have hm17:z 17∈K := affine_mem K (twoSlope_mem K z hm1 hm4 hm5 hm25) (twoConst_mem K z hm1 hm3 hm4 hm5 hm13 hm15 hm16 hm25) hn eqR
    have hm7:z 7∈K := by rw [twoSol7_eq z hz h23 h24];exact twoSol7_mem K z hm0 hm1 hm3 hm4 hm5 hm25
    have hm9:z 9∈K := by rw [twoSol9_eq z hz h23 h24];exact twoSol9_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm25
    have hm8:z 8∈K := by rw [twoSol8_eq z hz h23 h24];exact twoSol8_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm25
    have hm14:z 14∈K := by rw [twoSol14_eq z hz h23 h24];exact twoSol14_mem K z hm1 hm4 hm13 hm15 hm16
    have hm18:z 18∈K := by rw [twoSol18_eq z hz h23 h24];exact twoSol18_mem K z hm0 hm1 hm4 hm5 hm13 hm15 hm16 hm17 hm25
    have hm19:z 19∈K := by rw [twoSol19_eq z hz h23 h24];exact twoSol19_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm6 hm13 hm15 hm16 hm17 hm25
    apply short_source_impossible z hi p
    intro i hiv
    fin_cases i <;> first | contradiction | assumption

-- Coordinate elimination from QuarterRankSmallThree.chartThree_impossible.
theorem three_source (z:Source E) (hz:ZeroRows z) (h23:z 23=0) (h24:z 24=0) (h25:z 25=1)
    (hi:16 ≤ trRank (firstSlots 21 z)) : False := by
  have eqR: threeSlope z*z 16+threeConst z=0 := (threeResidual_affine z).symm.trans (threeResidual1_zero z hz h23 h24 h25)
  by_cases hn:threeSlope z=0
  · let p:Fin 15→E := ![z 0,z 1,z 2,z 3,z 4,z 8,z 10,z 11,z 12,z 13,z 14,z 15,z 16,z 17,z 20]
    let K:=IntermediateField.adjoin ℚ (range p)
    have hm0:z 0∈K := known p 0
    have hm1:z 1∈K := known p 1
    have hm2:z 2∈K := known p 2
    have hm3:z 3∈K := known p 3
    have hm4:z 4∈K := known p 4
    have hm8:z 8∈K := known p 5
    have hm10:z 10∈K := known p 6
    have hm11:z 11∈K := known p 7
    have hm12:z 12∈K := known p 8
    have hm13:z 13∈K := known p 9
    have hm14:z 14∈K := known p 10
    have hm15:z 15∈K := known p 11
    have hm16:z 16∈K := known p 12
    have hm17:z 17∈K := known p 13
    have hm20:z 20∈K := known p 14
    have he:z 7=0 := by unfold threeSlope at hn; linear_combination -hn
    have hm7:z 7∈K := by rw [he]; exact K.zero_mem
    have hm5:z 5∈K := by rw [threeSol5_eq z hz h23 h24 h25];exact threeSol5_mem K z
    have hm6:z 6∈K := by rw [threeSol6_eq z hz h23 h24 h25];exact threeSol6_mem K z hm1 hm4 hm7
    have hm9:z 9∈K := by rw [threeSol9_eq z hz h23 h24 h25];exact threeSol9_mem K z hm0 hm1 hm3 hm4 hm7
    have hm18:z 18∈K := by rw [threeSol18_eq z hz h23 h24 h25];exact threeSol18_mem K z hm7 hm13 hm15
    have hm19:z 19∈K := by rw [threeSol19_eq z hz h23 h24 h25];exact threeSol19_mem K z hm0 hm1 hm4 hm7 hm13 hm14 hm15 hm17
    apply short_source_impossible z hi p
    intro i hiv
    fin_cases i <;> first | contradiction | assumption
  · let p:Fin 15→E := ![z 0,z 1,z 2,z 3,z 4,z 7,z 8,z 10,z 11,z 12,z 13,z 14,z 15,z 17,z 20]
    let K:=IntermediateField.adjoin ℚ (range p)
    have hm0:z 0∈K := known p 0
    have hm1:z 1∈K := known p 1
    have hm2:z 2∈K := known p 2
    have hm3:z 3∈K := known p 3
    have hm4:z 4∈K := known p 4
    have hm7:z 7∈K := known p 5
    have hm8:z 8∈K := known p 6
    have hm10:z 10∈K := known p 7
    have hm11:z 11∈K := known p 8
    have hm12:z 12∈K := known p 9
    have hm13:z 13∈K := known p 10
    have hm14:z 14∈K := known p 11
    have hm15:z 15∈K := known p 12
    have hm17:z 17∈K := known p 13
    have hm20:z 20∈K := known p 14
    have hm16:z 16∈K := affine_mem K (threeSlope_mem K z hm7) (threeConst_mem K z hm1 hm4 hm7 hm13 hm14 hm15) hn eqR
    have hm5:z 5∈K := by rw [threeSol5_eq z hz h23 h24 h25];exact threeSol5_mem K z
    have hm6:z 6∈K := by rw [threeSol6_eq z hz h23 h24 h25];exact threeSol6_mem K z hm1 hm4 hm7
    have hm9:z 9∈K := by rw [threeSol9_eq z hz h23 h24 h25];exact threeSol9_mem K z hm0 hm1 hm3 hm4 hm7
    have hm18:z 18∈K := by rw [threeSol18_eq z hz h23 h24 h25];exact threeSol18_mem K z hm7 hm13 hm15
    have hm19:z 19∈K := by rw [threeSol19_eq z hz h23 h24 h25];exact threeSol19_mem K z hm0 hm1 hm4 hm7 hm13 hm14 hm15 hm17
    apply short_source_impossible z hi p
    intro i hiv
    fin_cases i <;> first | contradiction | assumption

-- Coordinate elimination from QuarterRankOneGeometry.chartOne_minor_impossible.
theorem one_minor_source (z:Source E) (hz:ZeroRows z) (hm:z 23=1)
    (hi:16 ≤ trRank (firstSlots 21 z)) {r:ℕ} (hr:r≤3)
    (rows:Fin r→Fin 3) (cols:Fin r→Fin 5) (hc:Function.Injective cols)
    (hd:((rankB (base10 z)).submatrix rows cols).det≠0)
    (hb:trRank (range (base10 z))≤((7+r:ℕ):ℕ∞)) : False := by
  let p:Fin 3→E:=![z 11,z 12,z 20]
  let S:=range (base10 z)∪range p∪freeSet cols (first5 z)
  let K:=IntermediateField.adjoin ℚ S
  let M:=AlgebraicIndependent.matroid ℚ E
  have hp:(range p).encard≤(3:ℕ∞) := by
    rw [←image_univ]
    exact (encard_image_le p univ).trans (by simp [encard_univ,ENat.card_eq_coe_fintype_card])
  have hb':∀ i,base10 z i∈K := fun i=>IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨i,rfl⟩))
  have hp':∀ i,p i∈K := fun i=>IntermediateField.subset_adjoin _ _ (Or.inl (Or.inr ⟨i,rfl⟩))
  have hf:∀ j∈freeCols cols,first5 z j∈K := fun j hj=>IntermediateField.subset_adjoin _ _ (Or.inr ⟨j,hj,rfl⟩)
  have hfirst:=kernel_pivot_mem K (rankB (base10 z)) (first5 z)
      (rankB_base K (base10 z) hb') (oneRankKernel z hz hm) rows cols hc hd hf
  have hS:trRank S≤15 := by
    have H:trRank S≤trRank (range (base10 z))+(range p).encard+(freeSet cols (first5 z)).encard :=
      (M.eRk_union_le_eRk_add_encard _ _).trans (add_le_add (M.eRk_union_le_eRk_add_encard _ _) le_rfl)
    have H' := H.trans (add_le_add (add_le_add hb hp) (freeSet_card_le cols hc (first5 z)))
    have hn:7+r+3+(5-r)=15 := by omega
    exact H'.trans (by exact_mod_cast hn.le)
  have hm5:z 5∈K := hb' 0
  have hm9:z 9∈K := hb' 1
  have hm1:z 1∈K := hb' 2
  have hm0:z 0∈K := hb' 3
  have hm4:z 4∈K := hb' 4
  have hm3:z 3∈K := hb' 5
  have hm2:z 2∈K := hb' 6
  have hm7:z 7∈K := hb' 7
  have hm24:z 24∈K := hb' 8
  have hm25:z 25∈K := hb' 9
  have hm17:z 17∈K := hfirst 0
  have hm14:z 14∈K := hfirst 1
  have hm16:z 16∈K := hfirst 2
  have hm13:z 13∈K := hfirst 3
  have hm15:z 15∈K := hfirst 4
  have hm11:z 11∈K := hp' 0
  have hm12:z 12∈K := hp' 1
  have hm20:z 20∈K := hp' 2
  have hm6:z 6∈K := by rw [oneSol6_eq z hz hm];exact oneSol6_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm7 hm24 hm25
  have hm8:z 8∈K := by rw [oneSol8_eq z hz hm];exact oneSol8_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm7 hm9 hm24 hm25
  have hm10:z 10∈K := by rw [oneSol10_eq z hz hm];exact oneSol10_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm7 hm9 hm24 hm25
  have hm18:z 18∈K := by rw [oneSol18_eq z hz hm];exact oneSol18_mem K z hm1 hm3 hm4 hm5 hm7 hm13 hm14 hm15 hm16 hm17 hm24
  have hm19:z 19∈K := by rw [oneSol19_eq z hz hm];exact oneSol19_mem K z hm0 hm1 hm2 hm3 hm4 hm5 hm7 hm9 hm13 hm14 hm15 hm16 hm17 hm24 hm25

  apply large_source_impossible z hi S hS
  intro i hiv
  fin_cases i <;> first | contradiction | assumption

-- Coordinate elimination from QuarterRankOneFinal.chartOne_impossible.
theorem one_source (z:Source E) (hz:ZeroRows z) (hm:z 23=1)
    (hi:16 ≤ trRank (firstSlots 21 z)) : False := by
  classical
  by_cases h3:HasMinor (rankB (base10 z)) 3
  · obtain ⟨rows,cols,hc,hd⟩:=h3
    exact one_minor_source z hz hm hi (by decide) rows cols hc hd (rank_range_le _)
  by_cases h2:HasMinor (rankB (base10 z)) 2
  · obtain ⟨rows,cols,hc,hd⟩:=h2
    exact one_minor_source z hz hm hi (by decide) rows cols hc hd
      (base_rank_le2 _ (no_three_D h3))
  by_cases h1:HasMinor (rankB (base10 z)) 1
  · obtain ⟨rows,cols,hc,hd⟩:=h1
    exact one_minor_source z hz hm hi (by decide) rows cols hc hd
      (base_rank_le1 _ (no_two_m01 h2) (no_two_m02 h2))
  · obtain ⟨rows,cols,hc,hd⟩:=has_zero_minor (rankB (base10 z))
    exact one_minor_source z hz hm hi (by decide) rows cols hc hd
      (base_rank0 _ (no_one_zero h1))

-- Coordinate elimination from QuarterRankCoreFinal.quarter_rank_core.
theorem quarter_source_core (z:Source E) (hi:16 ≤ trRank (firstSlots 21 z))
    (hz:ZeroRows z) : ∀ j:Fin 31,21≤j.val→z j=0 := by
  by_cases hm:z 23=0
  · by_cases hn:z 24=0
    · by_cases hf:z 25=0
      · exact free_odd_zero z hz hm hn hf
      · exfalso
        let t:Source E:=oddScale (z 25)⁻¹ z
        have H:16 ≤ trRank (firstSlots 21 t) := by dsimp [t];rw [scale_slots _ _ _ le_rfl];exact hi
        exact three_source t (zeroRows_oddScale _ _ hz)
          (by simp [t,oddScale,hm]) (by simp [t,oddScale,hn]) (by simp [t,oddScale,hf]) H
    · exfalso
      let t:Source E:=oddScale (z 24)⁻¹ z
      have H:16 ≤ trRank (firstSlots 21 t) := by dsimp [t];rw [scale_slots _ _ _ le_rfl];exact hi
      exact two_source t (zeroRows_oddScale _ _ hz)
        (by simp [t,oddScale,hm]) (by simp [t,oddScale,hn]) H
  · exfalso
    let t:Source E:=oddScale (z 23)⁻¹ z
    have H:16 ≤ trRank (firstSlots 21 t) := by dsimp [t];rw [scale_slots _ _ _ le_rfl];exact hi
    exact one_source t (zeroRows_oddScale _ _ hz) (by simp [t,oddScale,hm]) H


theorem second_source_bound (z : Source E)
    (hz : ∀ i : Fin 15, StagesB.H z (oddIndex i) = 0)
    (nz : ∃ j : Fin 31, 21 ≤ j.val ∧ z j ≠ 0) :
    trRank (firstSlots 21 z) ≤ 15 := by
  apply at_most (n:=15)
  intro hi
  have he : oddOut z = 0 := by
    rw [oddOut_original]
    exact funext hz
  obtain ⟨j,hj,ne⟩ := nz
  exact ne (quarter_source_core z hi (zeroRows_of_oddOut z he) j hj)

#print axioms second_source_bound
end
end MultiplicationBudget.BReflection.SourceDimension
