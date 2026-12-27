module
public import Ch4Geom.M009

-- Source DropUnion.BCanonicalCrossPrefix
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000

lemma bNorm_common_poly (t : Rank32.Shape) (u : Fin 25→ℝ) (j : Fin 8) (hj : j.val<6) :
    normPolyBasis25 t u j=nb u j := by
  let rows (a b c d e f : ℝ[X]) (i : Fin 8) : ℝ[X] := match i.val with
    | 0 => 1 | 1 => X | 2 => a | 3 => b | 4 => c | 5 => d | 6 => e | _ => f
  have same (a b c d e f g h : ℝ[X]) : rows a b c d e f j = rows a b c d g h j := by
    fin_cases j <;> first | rfl | norm_num at hj
  let a : ℝ[X] := X * X
  let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3
  let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3
  let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *
    (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)
  have rep (s : Rank32.Shape) :
      ∃ e f, normPolyBasis25 s u = rows a B C8 D12 e f := by
    cases s
    · let E16 : ℝ[X] := (B + C (u 9) * X + C (u 10) * a) *
        (D12 + C (u 11) * X + C (u 12) * a + C (u 13) * B + C (u 14) * C8)
      let F32 : ℝ[X] :=
        (E16 + C (u 15) * X + C (u 16) * a + C (u 17) * B + C (u 18) * C8 + C (u 19) * D12) *
        (E16 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
      exact ⟨E16,F32,rfl⟩
    · let E20 : ℝ[X] := (C8 + C (u 9) * X + C (u 10) * a + C (u 11) * B) *
        (D12 + C (u 12) * X + C (u 13) * a + C (u 14) * B + C (u 15) * C8)
      let F32 : ℝ[X] := (D12 + C (u 16) * X + C (u 17) * a + C (u 18) * B + C (u 19) * C8) *
        (E20 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
      exact ⟨E20,F32,rfl⟩
    · let E24 : ℝ[X] := (D12 + C (u 9) * X + C (u 10) * a + C (u 11) * B + C (u 12) * C8) *
        (D12 + C (u 13) * X + C (u 14) * a + C (u 15) * B + C (u 16) * C8)
      let F32 : ℝ[X] := (C8 + C (u 17) * X + C (u 18) * a + C (u 19) * B) *
        (E24 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
      exact ⟨E24,F32,rfl⟩
  obtain ⟨e,f,h⟩ := rep t
  obtain ⟨g,i,h'⟩ := rep .product20
  exact (congrFun h j).trans ((same a B C8 D12 e f g i).trans (congrFun h' j).symm)

lemma bNorm_common_vec (t : Rank32.Shape) (u : Fin 25→ℝ) (j : Fin 8) (hj : j.val<6) :
    normBasis25 t u j=normBasis25 .product20 u j := by
  change polyToE32 (normPolyBasis25 t u j)=polyToE32 (nb u j)
  rw [bNorm_common_poly t u j hj]

lemma bNorm_common_prefix (t : Rank32.Shape) (u : Fin 25→ℝ) (r : ℕ) (hr:r≤6) :
    firstBasisSpan8 (normBasis25 t u) r=firstBasisSpan8 (normBasis25 .product20 u) r := by
  unfold firstBasisSpan8
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,hj,bNorm_common_vec t u j (by omega)⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j,hj,(bNorm_common_vec t u j (by omega)).symm⟩

lemma bCanonical_cross_lower_diff (t : Rank32.Shape) (u : Fin 25→ℝ)
    (hd : (pivotBlock8 (shapePiv8 .product20) (normProj25 t u)).det≠0) :
    bLowerDiff (normProj25 t u) u := by
  intro i hi
  have h := common_pivot_lower .product20 t u i (by omega)
    (shapePiv_common6 .product20 t i hi) hd
  rw [bNorm_common_prefix t u i.val (by omega),bNorm_common_vec t u i hi] at h
  exact common_pivot_poly u i h

lemma bNorm_common_poly6 (t : Rank32.Shape) (u : Fin 25→ℝ) :
    normPrefixPoly6 t u=normPrefixPoly6 .product20 u := by
  unfold normPrefixPoly6
  congr 1
  ext x
  constructor
  · rintro ⟨j,hj,rfl⟩; exact ⟨j,hj,bNorm_common_poly t u j hj⟩
  · rintro ⟨j,hj,rfl⟩; exact ⟨j,hj,(bNorm_common_poly t u j hj).symm⟩

theorem bActualUpperSix_cross_zero (t : Rank32.Shape) (u : Fin 25→ℝ)
    (hd : (pivotBlock8 (shapePiv8 .product20) (normProj25 t u)).det≠0) {P : ℝ[X]}
    (hP : P∈normPrefixProd6 t u) : bActualUpperSix (normProj25 t u) (polyToE32 P)=0 := by
  have he : normPrefixProd6 t u=normPrefixProd6 .product20 u := by unfold normPrefixProd6; rw [bNorm_common_poly6 t u]
  rw [he] at hP
  have hM := bCenter_prod_mem u hP
  have hcap := hasCap_mono (by decide : 24≤32) (normPrefixProd_cap24 u hP)
  have hcap' := hasCap_mono (by decide : 24≤32) (V2_cap24 _ hM)
  have hD := bCanonical_cross_lower_diff t u hd
  unfold bActualUpperSix
  rw [bProjectorCenter_cross _ _ hD,shiftVec32_poly _ hcap,upperSixVec_actual,bProjectorPrefixCoords_cross _ _ hD]
  change upperSixTest (bCenteredPrefix u) (vecPoly32 (polyToE32 (bShiftLin (bCenter u) P)))=0
  rw [vecPoly32_polyToE32 hcap']
  exact upperSixTest_vanishes_on_V2 _ hM

#print axioms bCanonical_cross_lower_diff
#print axioms bActualUpperSix_cross_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
