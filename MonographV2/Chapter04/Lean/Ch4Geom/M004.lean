module
public import Ch4Geom.M003
public import Mathlib.Data.ZMod.Basic

-- Source DropUnion.BNormRankWitness
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Matrix
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 0

def bSampleInt (i : Fin 25) : ℤ :=
  match i.val with
  | 0 => -2
  | 1 => -4
  | 2 => -6
  | 3 => -8
  | 4 => 9
  | 5 => 7
  | 6 => 5
  | 7 => 3
  | 8 => 1
  | 9 => -1
  | 10 => -3
  | 11 => -5
  | 12 => -7
  | 13 => -9
  | 14 => 8
  | 15 => 6
  | 16 => 4
  | 17 => 2
  | 18 => 0
  | 19 => -2
  | 20 => -4
  | 21 => -6
  | 22 => -8
  | 23 => 9
  | _ => 7

def bSampleZmod : Fin 25 → ZMod 1009 := Int.castRingHom (ZMod 1009) ∘ bSampleInt

def bSampleRankLists : BTest → List (List (ZMod 1009))
  | .dLow => [[1],[0,1],[0,0,1],[0,0,0,1007,1],[0,0,0,1001,12,2,0,1005,1],[0,0,9,7,1007,1],[0,0,0,9,7,1007,1],[0,0,0,0,991,1004,11,1005,1]]
  | .mHigh => [[1],[0,1],[0,0,1],[0,0,0,1007,1],[0,0,0,1001,12,2,0,1005,1],[0,0,45,62,930,46,132,987,982,992,15,1003,1],[0,0,0,0,0,1001,12,2,0,1005,1],[0,0,0,0,1001,12,2,0,1005,1],[0,0,0,0,0,1007,1],[0,0,0,0,1007,1],[0,0,0,1],[0,0,0,0,0,919,930,220,838,791,176,32,7,962,27,1001,1],[0,0,0,0,45,62,930,46,132,987,982,992,15,1003,1],[0,0,0,45,62,930,46,132,987,982,992,15,1003,1],[0,0,0,0,0,0,64,817,112,48,68,897,8,4,16,1001,1]]
  | .mLow => [[1],[0,1],[0,0,1],[0,0,0,1007,1],[0,0,0,1001,12,2,0,1005,1],[0,0,45,62,930,46,132,987,982,992,15,1003,1],[0,0,1008,1006,2,7,2,0,1005,1],[0,0,0,1008,1006,2,7,2,0,1005,1],[0,0,0,0,2,5,1002,997,3,2,8,1003,1]]
  | .fW => [[1],[0,1],[0,0,1],[0,0,0,1007,1],[0,0,0,1001,12,2,0,1005,1],[0,0,45,62,930,46,132,987,982,992,15,1003,1],[0,0,0,0,7,535,770,398,618,57,318,652,746,759,876,161,691,784,7,779,375,795,66,997,1],[0,0,0,0,0,649,44,457,826,167,640,594,514,149,414,36,41,934,39,999,1],[0,0,0,0,0,919,930,220,838,791,176,32,7,962,27,1001,1],[0,0,0,0,45,62,930,46,132,987,982,992,15,1003,1],[0,0,0,45,62,930,46,132,987,982,992,15,1003,1],[0,0,0,0,0,0,64,817,112,48,68,897,8,4,16,1001,1],[0,0,0,0,0,1001,12,2,0,1005,1],[0,0,0,0,1001,12,2,0,1005,1],[0,0,0,0,0,1007,1],[0,0,0,0,1007,1],[0,0,0,1],[0,0,0,7,994,889,28,173,763,806,680,63,939,466,425,372,28,42,934,39,999,1],[0,0,0,0,7,994,889,28,173,763,806,680,63,939,466,425,372,28,42,934,39,999,1],[0,0,0,0,0,995,37,225,833,691,665,160,455,554,203,7,625,690,316,953,192,856,59,997,1],[0,0,0,0,0,953,204,794,324,702,131,492,481,532,806,160,138,457,388,828,935,836,658,819,334,780,79,995,1]]
  | .fU => [[1],[0,1],[0,0,1],[0,0,0,1007,1],[0,0,0,1001,12,2,0,1005,1],[0,0,45,62,930,46,132,987,982,992,15,1003,1],[0,0,7,994,889,28,173,763,806,680,63,939,466,425,372,28,42,934,39,999,1],[0,0,4,47,78,906,42,132,995,980,992,15,1003,1],[0,0,0,4,47,78,906,42,132,995,980,992,15,1003,1],[0,0,0,0,1001,919,900,284,822,787,160,44,5,962,27,1001,1],[0,0,0,0,977,681,957,845,586,67,506,818,498,141,382,52,39,934,39,999,1],[0,0,0,180,345,54,708,104,151,580,934,499,733,453,50,89,609,934,938,799,373,795,66,997,1]]

def bSampleInverseList : BTest → List (List (ZMod 1009))
  | .dLow => [[1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0],[0,0,1,187,374,439,613,463],[0,0,0,585,162,265,185,962],[0,0,0,320,640,49,810,43],[0,0,0,764,519,736,44,397],[0,0,0,493,986,539,839,728],[0,0,0,689,369,960,199,209]]
  | .mHigh => [[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,421,675,682,877,356,774,986,196],[0,0,0,0,1,2,4,348,367,435,3,555,461,575,757],[0,0,0,0,0,0,0,402,600,382,724,186,605,751,492],[0,0,0,0,0,0,0,753,994,949,272,306,790,292,758],[0,0,0,0,0,0,0,169,676,686,389,891,855,383,812],[0,0,0,0,0,0,0,520,62,249,965,521,953,169,50],[0,0,0,0,0,0,1,248,992,939,221,415,832,775,621],[0,0,0,0,0,1,2,853,383,507,306,928,52,991,101],[0,0,0,1,2,4,8,687,706,758,585,350,901,599,864],[0,0,0,0,0,0,0,428,703,794,302,981,873,281,135],[0,0,0,0,0,0,0,798,165,660,35,19,532,336,778],[0,0,0,0,0,0,0,245,980,893,55,884,51,304,515],[0,0,0,0,0,0,0,363,443,763,308,992,953,703,102]]
  | .mLow => [[1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0],[0,0,1,554,99,226,89,897,326],[0,0,0,997,986,458,870,997,225],[0,0,0,647,285,234,801,236,215],[0,0,0,178,356,889,628,563,653],[0,0,0,492,984,880,97,1007,450],[0,0,0,371,742,249,227,760,642],[0,0,0,697,385,688,133,277,688]]
  | .fW => [[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,52,208,832,197,340,773,865,213,258,808,952,549,550,405],[0,0,0,0,1,2,4,787,105,396,987,317,320,667,127,52,904,674,671,636,187],[0,0,0,0,0,0,0,907,602,390,755,804,13,758,466,932,474,917,275,966,463],[0,0,0,0,0,0,0,963,825,273,175,553,364,205,937,936,139,943,795,212,1000],[0,0,0,0,0,0,0,378,503,1003,229,41,444,247,524,621,619,652,742,495,354],[0,0,0,0,0,0,0,618,454,807,983,35,822,580,152,165,536,21,194,325,622],[0,0,0,0,0,0,0,294,167,668,66,833,107,423,40,556,902,228,869,835,77],[0,0,0,0,0,0,0,69,276,95,242,12,973,220,344,277,153,601,576,918,638],[0,0,0,0,0,0,0,167,668,654,264,331,584,221,535,433,918,981,135,33,592],[0,0,0,0,0,0,0,377,499,987,167,134,521,899,383,987,74,222,428,364,619],[0,0,0,0,0,0,0,381,515,42,416,583,79,324,887,119,990,281,761,42,196],[0,0,0,0,0,0,0,677,690,743,609,845,721,349,967,650,364,359,506,9,449],[0,0,0,0,0,0,1,398,583,312,440,159,816,857,893,821,598,299,298,33,908],[0,0,0,0,0,1,2,651,584,302,899,479,87,181,515,1005,541,821,277,384,64],[0,0,0,1,2,4,8,976,853,337,341,368,776,609,971,188,899,598,445,740,725],[0,0,0,0,0,0,0,600,382,519,876,994,945,328,79,790,602,190,461,964,789],[0,0,0,0,0,0,0,497,979,889,544,820,808,904,390,111,682,137,806,467,394],[0,0,0,0,0,0,0,194,776,77,929,651,356,698,2,132,196,352,113,515,614],[0,0,0,0,0,0,0,631,506,6,780,968,565,762,485,21,481,10,137,897,74]]
  | .fU => [[1,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0],[0,0,1,561,113,211,312,285,823,569,712,482],[0,0,0,874,740,727,400,361,120,437,377,67],[0,0,0,225,450,346,206,238,697,359,136,580],[0,0,0,950,891,221,558,940,226,876,447,5],[0,0,0,178,356,206,633,484,694,979,305,367],[0,0,0,212,424,632,861,867,830,902,818,190],[0,0,0,320,640,622,832,429,397,295,336,135],[0,0,0,424,848,165,497,51,153,119,283,33],[0,0,0,549,89,413,684,708,285,64,717,100],[0,0,0,794,579,335,595,678,437,988,238,838]]

def bSampleMatrix (t : BTest) : Matrix (Fin t.count) (Fin t.count) (ZMod 1009) :=
  fun i j => ((bSampleRankLists t).getD j.val []).getD i.val 0

def bSampleInverse (t : BTest) : Matrix (Fin t.count) (Fin t.count) (ZMod 1009) :=
  fun i j => ((bSampleInverseList t).getD i.val []).getD j.val 0

theorem bSample_lists (t : BTest) : bRankLists t bSampleZmod = bSampleRankLists t := by cases t <;> decide +kernel

theorem bSample_matrix (t : BTest) : bRankMat t bSampleZmod = bSampleMatrix t := by
  rw [bRankMat_eq_list]
  ext i j
  change ((bRankLists t bSampleZmod).getD j.val []).getD i.val 0 = ((bSampleRankLists t).getD j.val []).getD i.val 0
  rw [bSample_lists]

def bSampleCheckEntry (t : BTest) (i j : ℕ) : Bool :=
  decide ((∑ k ∈ Finset.range t.count,
    ((bSampleRankLists t).getD k []).getD i 0 * ((bSampleInverseList t).getD k []).getD j 0) =
    (if i=j then 1 else 0 : ZMod 1009))

theorem bSampleChecks (t : BTest) :
    (List.range t.count).all (fun i => (List.range t.count).all (bSampleCheckEntry t i)) = true := by
  cases t <;> decide +kernel

theorem bSample_inverse (t : BTest) : bSampleMatrix t * bSampleInverse t = 1 := by
  ext i j
  have h1 := (List.all_eq_true.mp (bSampleChecks t)) i.val (List.mem_range.mpr i.isLt)
  have h2 := (List.all_eq_true.mp h1) j.val (List.mem_range.mpr j.isLt)
  have h3 := of_decide_eq_true h2
  rw [Matrix.mul_apply,Matrix.one_apply]
  let f (k : ℕ) := ((bSampleRankLists t).getD k []).getD i.val 0 * ((bSampleInverseList t).getD k []).getD j.val 0
  change (∑ k : Fin t.count, f k.val) = if i=j then 1 else 0
  rw [Fin.sum_univ_eq_sum_range f]
  simpa only [Fin.ext_iff] using h3

theorem bSample_det (t : BTest) : (bRankMat t bSampleZmod).det ≠ 0 := by
  rw [bSample_matrix]
  intro hz
  have h := congrArg Matrix.det (bSample_inverse t)
  rw [Matrix.det_mul,hz,zero_mul,Matrix.det_one] at h
  exact (show (0 : ZMod 1009) ≠ 1 by decide) h

theorem bSample_rat_det (t : BTest) : (bRankMat t (Int.castRingHom ℚ ∘ bSampleInt)).det ≠ 0 := by
  have hZ : (bRankMat t bSampleInt).det ≠ 0 := by
    intro hz
    have h := congrArg (Int.castRingHom (ZMod 1009)) hz
    rw [map_zero, RingHom.map_det] at h
    change ((bRankMat t bSampleInt).map (Int.castRingHom (ZMod 1009))).det = 0 at h
    rw [bRankMat_map] at h
    exact bSample_det t h
  have he := (Int.castRingHom ℚ).map_det (bRankMat t bSampleInt)
  change (Int.castRingHom ℚ) (bRankMat t bSampleInt).det = ((bRankMat t bSampleInt).map (Int.castRingHom ℚ)).det at he
  rw [bRankMat_map] at he
  rw [←he]
  intro hz
  exact hZ (Int.cast_injective (α:=ℚ) (hz.trans (Int.cast_zero : ((0:ℤ):ℚ)=0).symm))

theorem bRank_actual_generic (t : BTest) (u : Fin 25→ℝ) (hi : AlgebraicIndependent ℚ u) :
    LinearIndependent ℝ (bRankCol t u) :=
  bRank_generic_of_witness t (Int.castRingHom ℚ ∘ bSampleInt) (bSample_rat_det t) u hi

#print axioms bRank_actual_generic
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1

-- Source DropUnion.BRankSeparation
section PhysicalPart2
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section

/-- Independence of a joined low/high family implies that every high linear combination in the low span has all high coordinates zero. -/
theorem split_rank_high_zero {a b : ℕ} {F : Fin (a+b)→ℝ[X]} (hli : LinearIndependent ℝ F)
    (c : Fin b→ℝ) (hm : (∑ j : Fin b, c j • F (Fin.natAdd a j)) ∈
      Submodule.span ℝ (Set.range (fun j : Fin a=>F (Fin.castAdd b j)))) : c=0 := by
  obtain ⟨d,hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
  let e : Fin (a+b)→ℝ := Fin.append (fun i=> -d i) c
  have hsum : ∑ i : Fin (a+b),e i • F i=0 := by
    rw [Fin.sum_univ_add]
    simp only [e,Fin.append_left,Fin.append_right,neg_smul,Finset.sum_neg_distrib,hd,neg_add_cancel]
  have hz := Fintype.linearIndependent_iff.mp hli e hsum
  funext j
  simpa only [e,Fin.append_right,Pi.zero_apply] using hz (Fin.natAdd a j)

/-- Membership in the span of an arbitrary initial portion of the exact pivot family. -/
def normPrefixSpan (s : Rank32.Shape) (u : Fin 25→ℝ) (i : ℕ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ {P | ∃ j : Fin 8, j.val < i ∧ P=normPolyBasis25 s u j}

theorem normProj_eq_sub_mem_prefix (s : Rank32.Shape) (u v : Fin 25→ℝ)
    (he : normProj25 s u=normProj25 s v) (i : Fin 8) :
    normPolyBasis25 s v i - normPolyBasis25 s u i ∈ normPrefixSpan s u i.val := by
  obtain ⟨c,hc,heq⟩ := normProj_eq_lower_rel s u v he i
  rw [heq]
  apply Submodule.sum_mem _
  intro j _
  by_cases hj : j.val < i.val
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,hj,rfl⟩)
  · rw [hc j (Nat.le_of_not_gt hj),zero_smul]
    exact Submodule.zero_mem _

/-- The actual low span of each recovery matrix; all other columns are the independent high test. -/
def BTest.low : BTest→ℕ
  | .dLow=>5 | .mHigh=>11 | .mLow=>6 | .fW=>17 | .fU=>7

def BTest.high : BTest→ℕ
  | .dLow=>3 | .mHigh=>4 | .mLow=>3 | .fW=>4 | .fU=>5

theorem BTest.low_add_high (t : BTest) : t.low+t.high=t.count := by cases t <;> decide

def bRankSplit (t : BTest) (u : Fin 25→ℝ) (j : Fin (t.low+t.high)) : ℝ[X] :=
  bRankCol t u (Fin.cast (BTest.low_add_high t) j)

def bRankLowSpan (t : BTest) (u : Fin 25→ℝ) : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ (Set.range (fun j : Fin t.low=>bRankSplit t u (Fin.castAdd t.high j)))

def bRankHigh (t : BTest) (u : Fin 25→ℝ) (j : Fin t.high) : ℝ[X] :=
  bRankSplit t u (Fin.natAdd t.low j)

theorem bRank_high_zero (t : BTest) (u : Fin 25→ℝ) (hi : AlgebraicIndependent ℚ u)
    (c : Fin t.high→ℝ) (hm : (∑ j : Fin t.high,c j • bRankHigh t u j) ∈ bRankLowSpan t u) : c=0 := by
  apply split_rank_high_zero (F:=bRankSplit t u) _ c hm
  exact (bRank_actual_generic t u hi).comp (Fin.cast (BTest.low_add_high t)) (Fin.cast_injective _)

#print axioms split_rank_high_zero
#print axioms normProj_eq_sub_mem_prefix
#print axioms bRank_high_zero
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart2

-- Source DropUnion.BPrefixRecovery
section PhysicalPart3
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

abbrev nb (u : Fin 25→ℝ) := normPolyBasis25 .product20 u

lemma normProj_diff_coeff_zero_above_prefix (s : Rank32.Shape) (u v : Fin 25→ℝ)
    (he : normProj25 s u=normProj25 s v) (i : Fin 8) (k : ℕ)
    (hk : ∀ j : Fin 8, j < i → wirePivotDeg s j < k) :
    (normPolyBasis25 s v i-normPolyBasis25 s u i).coeff k=0 := by
  obtain ⟨c,hc,heq⟩ := normProj_eq_lower_rel s u v he i
  rw [heq,coeff_sum_finset]
  apply Finset.sum_eq_zero
  intro j _
  rw [poly_coeff_smul]
  by_cases hj : j < i
  · rw [(normPolyBasis25_triangular s u j).1 _ (hk j hj),mul_zero]
  · rw [hc j (le_of_not_gt hj),zero_mul]

theorem b_quartic_recover (u v : Fin 25→ℝ) (he : normProj25 .product20 u=normProj25 .product20 v) : u 0=v 0 := by
  have h := normProj_diff_coeff_zero_above_prefix .product20 u v he 3 3 (by intro j hj; fin_cases j <;> simp_all [wirePivotDeg])
  change ((X^4+C (v 0)*X^3)-(X^4+C (u 0)*X^3)).coeff 3=0 at h
  simp [coeff_C_mul,coeff_X_pow] at h
  linarith

/-- The true octic coefficients are recovered from the quotient by the preceding quartic span. -/
theorem b_octic_recover (u v : Fin 25→ℝ) (he : normProj25 .product20 u=normProj25 .product20 v)
    (hi : AlgebraicIndependent ℚ u) : u 0=v 0 ∧ u 1=v 1 ∧ u 2=v 2 ∧ u 3=v 3 := by
  have h0 := b_quartic_recover u v he
  let sel : Fin (4+3)→Fin 15 := ![0,1,2,3,8,9,10]
  let F : Fin (4+3)→ℝ[X] := fun j=>bRankCol .mHigh u (sel j)
  have hsel : Function.Injective sel := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [sel]
  have hli : LinearIndependent ℝ F := (bRank_actual_generic .mHigh u hi).comp sel hsel
  let c : Fin 3→ℝ := ![v 1-u 1,v 2-u 2,v 3-u 3]
  have hspan : normPrefixSpan .product20 u 4 ≤ Submodule.span ℝ (Set.range (fun j : Fin 4=>F (Fin.castAdd 3 j))) := by
    apply Submodule.span_le.mpr
    rintro P ⟨j,hj,rfl⟩
    fin_cases j
    · exact Submodule.subset_span ⟨(0 : Fin 4), by change nb u 0 = nb u 0; rfl⟩
    · exact Submodule.subset_span ⟨(1 : Fin 4), by change nb u 1 = nb u 1; rfl⟩
    · exact Submodule.subset_span ⟨(2 : Fin 4), by change nb u 2 = nb u 2; rfl⟩
    · exact Submodule.subset_span ⟨(3 : Fin 4), by change nb u 3 = nb u 3; rfl⟩
    · norm_num at hj
    · norm_num at hj
    · norm_num at hj
    · norm_num at hj
  have hmem : (∑ j : Fin 3,c j • F (Fin.natAdd 4 j)) ∈ Submodule.span ℝ (Set.range (fun j : Fin 4=>F (Fin.castAdd 3 j))) := by
    apply hspan
    have h := normProj_eq_sub_mem_prefix .product20 u v he 4
    have heq : (∑ j : Fin 3,c j • F (Fin.natAdd 4 j)) = nb v 4 - nb u 4 := by
      rw [Fin.sum_univ_three]
      let B : ℝ[X] := X^4+C (u 0)*X^3
      change (v 1-u 1) • (B*(X*X)) + (v 2-u 2) • (B*X) + (v 3-u 3) • X^3 =
        ((X^4+C (v 0)*X^3)*(X^4+C (v 0)*X^3) + C (v 1)*((X*X)*(X^4+C (v 0)*X^3)) + C (v 2)*(X*(X^4+C (v 0)*X^3)) + C (v 3)*X^3) -
          (B*B+C (u 1)*((X*X)*B)+C (u 2)*(X*B)+C (u 3)*X^3)
      rw [←h0]
      simp only [Polynomial.smul_eq_C_mul,map_sub]
      dsimp [B]
      ring
    rw [heq]
    exact h
  have hc := split_rank_high_zero hli c hmem
  have h1 := congrFun hc (0 : Fin 3)
  have h2 := congrFun hc (1 : Fin 3)
  have h3 := congrFun hc (2 : Fin 3)
  change v 1-u 1=0 at h1
  change v 2-u 2=0 at h2
  change v 3-u 3=0 at h3
  exact ⟨h0,by linarith,by linarith,by linarith⟩

#print axioms b_octic_recover
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart3

-- Source DropUnion.BDodecicRecovery
section PhysicalPart4
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Polynomial
noncomputable section
set_option maxHeartbeats 1000000

def bDLeft (u : Fin 25→ℝ) : ℝ[X] := nb u 3+C (u 4)*X+C (u 5)*(X*X)
def bDRightLow (u : Fin 25→ℝ) : ℝ[X] := C (u 6)*X+C (u 7)*(X*X)+C (u 8)*nb u 3

lemma bD_factor (u : Fin 25→ℝ) : nb u 5 = bDLeft u*(nb u 4+bDRightLow u) := by
  change bDLeft u * (nb u 4 + C (u 6)*X + C (u 7)*(X*X) + C (u 8)*nb u 3) = _
  unfold bDRightLow
  rw [←add_assoc,←add_assoc]

lemma bDLeft_cap (u : Fin 25→ℝ) : HasCap 4 (bDLeft u) := by
  unfold bDLeft
  apply hasCap_add (hasCap_add (normPolyBasis25_triangular .product20 u 3).1 (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X)))
  exact hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_mul hasCap_X hasCap_X))

lemma bDRightLow_cap (u : Fin 25→ℝ) : HasCap 4 (bDRightLow u) := by
  unfold bDRightLow
  apply hasCap_add (hasCap_add (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X)) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_mul hasCap_X hasCap_X))))
  exact hasCap_C_mul _ (normPolyBasis25_triangular .product20 u 3).1

lemma bD_factors_recover (u v : Fin 25→ℝ) (he : normProj25 .product20 u=normProj25 .product20 v)
    (hB : nb u 3=nb v 3) (hH : nb u 4=nb v 4) : u 4=v 4 ∧ u 5=v 5 := by
  let H := nb u 4
  let R := bDLeft v*bDRightLow v-bDLeft u*bDRightLow u
  have hdiff : nb v 5-nb u 5=C (v 4-u 4)*(X*H)+C (v 5-u 5)*(X*(X*H))+R := by
    rw [bD_factor,bD_factor]
    dsimp [R,H,bDLeft]
    rw [←hB,←hH]
    simp only [map_sub]
    ring
  have hcap : HasCap 8 R := hasCap_sub (hasCap_mul (bDLeft_cap v) (bDRightLow_cap v)) (hasCap_mul (bDLeft_cap u) (bDRightLow_cap u))
  have h10 := normProj_diff_coeff_zero_above_prefix .product20 u v he 5 10 (by intro j hj; fin_cases j <;> simp_all [wirePivotDeg])
  have h9 := normProj_diff_coeff_zero_above_prefix .product20 u v he 5 9 (by intro j hj; fin_cases j <;> simp_all [wirePivotDeg])
  have hH8 : H.coeff 8=1 := (normPolyBasis25_triangular .product20 u 4).2
  have hH9 : H.coeff 9=0 := (normPolyBasis25_triangular .product20 u 4).1 9 (by decide)
  rw [hdiff] at h10 h9
  simp only [coeff_add,coeff_C_mul,coeff_X_mul] at h10 h9
  rw [hH8,hH9,hcap 10 (by decide)] at h10
  have h5 : u 5=v 5 := by linarith
  rw [hH8,hcap 9 (by decide),h5,sub_self,zero_mul] at h9
  exact ⟨by linarith,h5⟩

theorem b_dodecic_recover (u v : Fin 25→ℝ) (he : normProj25 .product20 u=normProj25 .product20 v)
    (hi : AlgebraicIndependent ℚ u) : ∀ j : Fin 25, j.val < 9 → u j=v j := by
  obtain ⟨h0,h1,h2,h3⟩ := b_octic_recover u v he hi
  have hB : nb u 3=nb v 3 := by change X^4+C (u 0)*X^3=X^4+C (v 0)*X^3; rw [h0]
  have hH : nb u 4=nb v 4 := by
    let B (w : Fin 25→ℝ) : ℝ[X] := X^4+C (w 0)*X^3
    change B u*B u+C (u 1)*((X*X)*B u)+C (u 2)*(X*B u)+C (u 3)*X^3 = B v*B v+C (v 1)*((X*X)*B v)+C (v 2)*(X*B v)+C (v 3)*X^3
    dsimp [B]
    rw [h0,h1,h2,h3]
  obtain ⟨h4,h5⟩ := bD_factors_recover u v he hB hH
  have hLf : bDLeft u=bDLeft v := by unfold bDLeft; rw [hB,h4,h5]
  have hdiff : nb v 5-nb u 5 = bDLeft u*(C (v 6-u 6)*X+C (v 7-u 7)*(X*X)+C (v 8-u 8)*nb u 3) := by
    rw [bD_factor,bD_factor,←hLf,←hH]
    unfold bDRightLow
    rw [←hB]
    simp only [map_sub]
    ring
  let c : Fin BTest.dLow.high→ℝ := fun j=> match j.val with | 0=>v 6-u 6 | 1=>v 7-u 7 | _=>v 8-u 8
  have hspan : normPrefixSpan .product20 u 5 ≤ bRankLowSpan .dLow u := by
    apply Submodule.span_le.mpr
    rintro P ⟨j,hj,rfl⟩
    fin_cases j
    · exact Submodule.subset_span ⟨⟨0,by decide⟩,by change nb u 0=nb u 0; rfl⟩
    · exact Submodule.subset_span ⟨⟨1,by decide⟩,by change nb u 1=nb u 1; rfl⟩
    · exact Submodule.subset_span ⟨⟨2,by decide⟩,by change nb u 2=nb u 2; rfl⟩
    · exact Submodule.subset_span ⟨⟨3,by decide⟩,by change nb u 3=nb u 3; rfl⟩
    · exact Submodule.subset_span ⟨⟨4,by decide⟩,by change nb u 4=nb u 4; rfl⟩
    · norm_num at hj
    · norm_num at hj
    · norm_num at hj
  have hmem : (∑ j : Fin BTest.dLow.high,c j • bRankHigh .dLow u j) ∈ bRankLowSpan .dLow u := by
    have h := hspan (normProj_eq_sub_mem_prefix .product20 u v he 5)
    rw [hdiff] at h
    change (∑ j : Fin 3,c j • bRankHigh .dLow u j) ∈ _
    rw [Fin.sum_univ_three]
    change (v 6-u 6) • (bDLeft u*X)+(v 7-u 7) • (bDLeft u*(X*X))+(v 8-u 8) • (bDLeft u*nb u 3) ∈ _
    have heq : (v 6-u 6) • (bDLeft u*X)+(v 7-u 7) • (bDLeft u*(X*X))+(v 8-u 8) • (bDLeft u*nb u 3) = bDLeft u*(C (v 6-u 6)*X+C (v 7-u 7)*(X*X)+C (v 8-u 8)*nb u 3) := by simp only [smul_eq_C_mul]; ring
    rwa [heq]
  have hc := bRank_high_zero .dLow u hi c hmem
  have h6 := congrFun hc ⟨0,by decide⟩
  have h7 := congrFun hc ⟨1,by decide⟩
  have h8 := congrFun hc ⟨2,by decide⟩
  change v 6-u 6=0 at h6
  change v 7-u 7=0 at h7
  change v 8-u 8=0 at h8
  intro j hj
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · change u 6=v 6; linarith
  · change u 7=v 7; linarith
  · change u 8=v 8; linarith
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj
  · norm_num at hj


#print axioms b_dodecic_recover
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart4

-- Source BV2Span
section PhysicalPart5
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 1000000
theorem bV2_basis_products (u : Fin 25→ℝ) (i j : Fin 6) :
    normBasis25R .product20 u (Fin.castLE (by decide : 6≤8) i) *
      normBasis25R .product20 u (Fin.castLE (by decide : 6≤8) j) ∈ bRankLowSpan .fW u := by
  let b := normBasis25R .product20 u
  let S := bRankLowSpan .fW u
  have hc (k : Fin (17:ℕ)) : bRankSplit .fW u (Fin.castAdd (4:ℕ) k) ∈ S :=
    Submodule.subset_span ⟨k,rfl⟩
  have Cmem (r : ℝ) {p : ℝ[X]} (hp : p ∈ S) : C r*p∈S := by
    simpa only [smul_eq_C_mul] using S.smul_mem r hp
  have h0 : b 0 ∈ S := hc 0
  have h1 : b 1 ∈ S := hc 1
  have h2 : b 2 ∈ S := hc 2
  have h3 : b 3 ∈ S := hc 3
  have h4 : b 4 ∈ S := hc 4
  have h5 : b 5 ∈ S := hc 5
  have h6 : b 5*b 5 ∈ S := hc 6
  have h7 : b 5*b 4 ∈ S := hc 7
  have h8 : b 5*b 3 ∈ S := hc 8
  have h9 : b 5*b 2 ∈ S := hc 9
  have h10 : b 5*b 1 ∈ S := hc 10
  have h11 : b 4*b 4 ∈ S := hc 11
  have h12 : b 4*b 2 ∈ S := hc 12
  have h13 : b 4*b 1 ∈ S := hc 13
  have h14 : b 3*b 2 ∈ S := hc 14
  have h15 : b 3*b 1 ∈ S := hc 15
  have h16 : X^3 ∈ S := hc 16

  have hb0 : b 0=1 := rfl
  have hb1 : b 1=X := rfl
  have hb2 : b 2=X*X := rfl
  have hb3 : b 3=X^4+C (u 0)*X^3 := rfl
  have hb4 : b 4=b 3*b 3+C (u 1)*(b 2*b 3)+C (u 2)*(b 1*b 3)+C (u 3)*X^3 := rfl
  have hb5 : b 5=(b 3+C (u 4)*b 1+C (u 5)*b 2)*(b 4+C (u 6)*b 1+C (u 7)*b 2+C (u 8)*b 3) := rfl
  have h11p : b 1*b 1∈S := h2
  have h12p : b 1*b 2∈S := by
    have he : b 1*b 2=(X:ℝ[X])^3 := by rw [hb1,hb2]; ring
    rw [he]; exact h16
  have h22p : b 2*b 2∈S := by
    have he : b 2*b 2=b 3-C (u 0)*X^3 := by rw [hb2,hb3]; ring
    rw [he]
    exact S.sub_mem h3 (Cmem _ h16)
  have h23p : b 2*b 3∈S := by simpa only [mul_comm] using h14
  have h13p : b 1*b 3∈S := by simpa only [mul_comm] using h15
  have h33p : b 3*b 3∈S := by
    have he : b 3*b 3=b 4-C (u 1)*(b 2*b 3)-C (u 2)*(b 1*b 3)-C (u 3)*X^3 := by rw [hb4]; ring
    rw [he]
    exact S.sub_mem (S.sub_mem (S.sub_mem h4 (Cmem _ h23p)) (Cmem _ h13p)) (Cmem _ h16)
  have h34p : b 3*b 4∈S := by
    have he : b 3*b 4=b 5-C (u 4)*(b 4*b 1)-C (u 5)*(b 4*b 2)-
      C (u 6)*(b 3*b 1)-C (u 7)*(b 3*b 2)-C (u 8)*(b 3*b 3)-
      C (u 4*u 6)*(b 1*b 1)-C (u 4*u 7)*(b 1*b 2)-
      C (u 4*u 8)*(b 1*b 3)-C (u 5*u 6)*(b 1*b 2)-
      C (u 5*u 7)*(b 2*b 2)-C (u 5*u 8)*(b 2*b 3) := by
      rw [hb5]
      simp only [map_mul]
      ring
    rw [he]
    repeat' apply S.sub_mem
    all_goals first | exact h5 | exact Cmem _ h13 | exact Cmem _ h12 | exact Cmem _ h15 | exact Cmem _ h14 | exact Cmem _ h33p | exact Cmem _ h11p | exact Cmem _ h12p | exact Cmem _ h13p | exact Cmem _ h22p | exact Cmem _ h23p
  change b (Fin.castLE _ i)*b (Fin.castLE _ j)∈S
  fin_cases i <;> fin_cases j
  · change b 0*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h0
  · change b 0*b 1∈S
    simpa only [hb0,one_mul,mul_one] using h1
  · change b 0*b 2∈S
    simpa only [hb0,one_mul,mul_one] using h2
  · change b 0*b 3∈S
    simpa only [hb0,one_mul,mul_one] using h3
  · change b 0*b 4∈S
    simpa only [hb0,one_mul,mul_one] using h4
  · change b 0*b 5∈S
    simpa only [hb0,one_mul,mul_one] using h5
  · change b 1*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h1
  · change b 1*b 1∈S
    exact h11p
  · change b 1*b 2∈S
    exact h12p
  · change b 1*b 3∈S
    exact h13p
  · change b 1*b 4∈S
    simpa only [mul_comm] using h13
  · change b 1*b 5∈S
    simpa only [mul_comm] using h10
  · change b 2*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h2
  · change b 2*b 1∈S
    simpa only [mul_comm] using h12p
  · change b 2*b 2∈S
    exact h22p
  · change b 2*b 3∈S
    exact h23p
  · change b 2*b 4∈S
    simpa only [mul_comm] using h12
  · change b 2*b 5∈S
    simpa only [mul_comm] using h9
  · change b 3*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h3
  · change b 3*b 1∈S
    simpa only [mul_comm] using h13p
  · change b 3*b 2∈S
    simpa only [mul_comm] using h23p
  · change b 3*b 3∈S
    exact h33p
  · change b 3*b 4∈S
    exact h34p
  · change b 3*b 5∈S
    simpa only [mul_comm] using h8
  · change b 4*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h4
  · change b 4*b 1∈S
    exact h13
  · change b 4*b 2∈S
    exact h12
  · change b 4*b 3∈S
    simpa only [mul_comm] using h34p
  · change b 4*b 4∈S
    exact h11
  · change b 4*b 5∈S
    simpa only [mul_comm] using h7
  · change b 5*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h5
  · change b 5*b 1∈S
    exact h10
  · change b 5*b 2∈S
    exact h9
  · change b 5*b 3∈S
    exact h8
  · change b 5*b 4∈S
    exact h7
  · change b 5*b 5∈S
    exact h6

theorem bV2_prefix_products (u : Fin 25→ℝ) {p q : ℝ[X]}
    (hp : p∈normPrefixSpan .product20 u 6)
    (hq : q∈normPrefixSpan .product20 u 6) :
    p*q∈bRankLowSpan .fW u := by
  unfold normPrefixSpan at hp hq
  induction hp, hq using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    let i' : Fin 6 := ⟨i.val,hi⟩
    let j' : Fin 6 := ⟨j.val,hj⟩
    have ei : Fin.castLE (by decide : 6≤8) i'=i := Fin.ext rfl
    have ej : Fin.castLE (by decide : 6≤8) j'=j := Fin.ext rfl
    simpa only [ei,ej,normBasis25R_real] using bV2_basis_products u i' j'
  | zero_left => simp
  | zero_right => simp
  | add_left x y z hx hy hz h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | add_right x y z hx hy hz h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul_left r x y hx hy h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r x y hx hy h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
#print axioms bV2_basis_products
#print axioms bV2_prefix_products
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart5

-- Source BMHighSpan
section PhysicalPart6
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Polynomial Set
noncomputable section
set_option maxHeartbeats 1000000

theorem b_mHigh_basis_mem (u : Fin 25→ℝ) (i : Fin 6) :
    normBasis25R .product20 u (Fin.castLE (by decide : 6≤8) i) ∈ bRankLowSpan .mHigh u := by
  fin_cases i
  · exact Submodule.subset_span ⟨(⟨0,by decide⟩ : Fin (BTest.low .mHigh)),rfl⟩
  · exact Submodule.subset_span ⟨(⟨1,by decide⟩ : Fin (BTest.low .mHigh)),rfl⟩
  · exact Submodule.subset_span ⟨(⟨2,by decide⟩ : Fin (BTest.low .mHigh)),rfl⟩
  · exact Submodule.subset_span ⟨(⟨3,by decide⟩ : Fin (BTest.low .mHigh)),rfl⟩
  · exact Submodule.subset_span ⟨(⟨4,by decide⟩ : Fin (BTest.low .mHigh)),rfl⟩
  · exact Submodule.subset_span ⟨(⟨5,by decide⟩ : Fin (BTest.low .mHigh)),rfl⟩

theorem b_mHigh_basis_products (u : Fin 25→ℝ) (i : Fin 5) (j : Fin 4) :
    normBasis25R .product20 u (Fin.castLE (by decide : 5≤8) i) *
      normBasis25R .product20 u (Fin.castLE (by decide : 4≤8) j) ∈ bRankLowSpan .mHigh u := by
  let b := normBasis25R .product20 u
  let S := bRankLowSpan .mHigh u
  have hc (k : Fin 11) : bRankSplit .mHigh u (Fin.castAdd (4:ℕ) k) ∈ S :=
    Submodule.subset_span ⟨k,rfl⟩
  have Cmem (r : ℝ) {p : ℝ[X]} (hp : p∈S) : C r*p∈S := by
    simpa only [smul_eq_C_mul] using S.smul_mem r hp
  have h0 : b 0∈S := hc 0
  have h1 : b 1∈S := hc 1
  have h2 : b 2∈S := hc 2
  have h3 : b 3∈S := hc 3
  have h4 : b 4∈S := hc 4
  have h5 : b 5∈S := hc 5
  have h12 : b 4*b 2∈S := hc 6
  have h13 : b 4*b 1∈S := hc 7
  have h14 : b 3*b 2∈S := hc 8
  have h15 : b 3*b 1∈S := hc 9
  have h16 : X^3∈S := hc 10
  have hb0 : b 0=1 := rfl
  have hb1 : b 1=X := rfl
  have hb2 : b 2=X*X := rfl
  have hb3 : b 3=X^4+C (u 0)*X^3 := rfl
  have hb4 : b 4=b 3*b 3+C (u 1)*(b 2*b 3)+C (u 2)*(b 1*b 3)+C (u 3)*X^3 := rfl
  have hb5 : b 5=(b 3+C (u 4)*b 1+C (u 5)*b 2)*(b 4+C (u 6)*b 1+C (u 7)*b 2+C (u 8)*b 3) := rfl
  have h11p : b 1*b 1∈S := h2
  have h12p : b 1*b 2∈S := by
    have he : b 1*b 2=(X:ℝ[X])^3 := by rw [hb1,hb2]; ring
    rw [he]; exact h16
  have h22p : b 2*b 2∈S := by
    have he : b 2*b 2=b 3-C (u 0)*X^3 := by rw [hb2,hb3]; ring
    rw [he]
    exact S.sub_mem h3 (Cmem _ h16)
  have h23p : b 2*b 3∈S := by simpa only [mul_comm] using h14
  have h13p : b 1*b 3∈S := by simpa only [mul_comm] using h15
  have h33p : b 3*b 3∈S := by
    have he : b 3*b 3=b 4-C (u 1)*(b 2*b 3)-C (u 2)*(b 1*b 3)-C (u 3)*X^3 := by rw [hb4]; ring
    rw [he]
    exact S.sub_mem (S.sub_mem (S.sub_mem h4 (Cmem _ h23p)) (Cmem _ h13p)) (Cmem _ h16)
  have h34p : b 3*b 4∈S := by
    have he : b 3*b 4=b 5-C (u 4)*(b 4*b 1)-C (u 5)*(b 4*b 2)-
      C (u 6)*(b 3*b 1)-C (u 7)*(b 3*b 2)-C (u 8)*(b 3*b 3)-
      C (u 4*u 6)*(b 1*b 1)-C (u 4*u 7)*(b 1*b 2)-
      C (u 4*u 8)*(b 1*b 3)-C (u 5*u 6)*(b 1*b 2)-
      C (u 5*u 7)*(b 2*b 2)-C (u 5*u 8)*(b 2*b 3) := by
      rw [hb5]
      simp only [map_mul]
      ring
    rw [he]
    repeat' apply S.sub_mem
    all_goals first | exact h5 | exact Cmem _ h13 | exact Cmem _ h12 | exact Cmem _ h15 | exact Cmem _ h14 | exact Cmem _ h33p | exact Cmem _ h11p | exact Cmem _ h12p | exact Cmem _ h13p | exact Cmem _ h22p | exact Cmem _ h23p
  change b (Fin.castLE _ i)*b (Fin.castLE _ j)∈S
  fin_cases i <;> fin_cases j
  · change b 0*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h0
  · change b 0*b 1∈S
    simpa only [hb0,one_mul,mul_one] using h1
  · change b 0*b 2∈S
    simpa only [hb0,one_mul,mul_one] using h2
  · change b 0*b 3∈S
    simpa only [hb0,one_mul,mul_one] using h3
  · change b 1*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h1
  · change b 1*b 1∈S
    exact h11p
  · change b 1*b 2∈S
    exact h12p
  · change b 1*b 3∈S
    exact h13p
  · change b 2*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h2
  · change b 2*b 1∈S
    simpa only [mul_comm] using h12p
  · change b 2*b 2∈S
    exact h22p
  · change b 2*b 3∈S
    exact h23p
  · change b 3*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h3
  · change b 3*b 1∈S
    simpa only [mul_comm] using h13p
  · change b 3*b 2∈S
    simpa only [mul_comm] using h23p
  · change b 3*b 3∈S
    exact h33p
  · change b 4*b 0∈S
    simpa only [hb0,one_mul,mul_one] using h4
  · change b 4*b 1∈S
    exact h13
  · change b 4*b 2∈S
    exact h12
  · change b 4*b 3∈S
    simpa only [mul_comm] using h34p

theorem b_mHigh_prefix_mem (u : Fin 25→ℝ) {p : ℝ[X]}
    (hp : p∈normPrefixSpan .product20 u 6) : p∈bRankLowSpan .mHigh u := by
  unfold normPrefixSpan at hp
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    let i' : Fin 6 := ⟨i.val,hi⟩
    have ei : Fin.castLE (by decide : 6≤8) i'=i := Fin.ext rfl
    simpa only [ei,normBasis25R_real] using b_mHigh_basis_mem u i'
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
  | smul r _ _ h => exact Submodule.smul_mem _ r h

theorem b_mHigh_prefix_products (u : Fin 25→ℝ) {p q : ℝ[X]}
    (hp : p∈normPrefixSpan .product20 u 5)
    (hq : q∈normPrefixSpan .product20 u 4) :
    p*q∈bRankLowSpan .mHigh u := by
  unfold normPrefixSpan at hp hq
  induction hp, hq using Submodule.span_induction₂ with
  | mem_mem x y hx hy =>
    obtain ⟨i,hi,rfl⟩ := hx
    obtain ⟨j,hj,rfl⟩ := hy
    let i' : Fin 5 := ⟨i.val,hi⟩
    let j' : Fin 4 := ⟨j.val,hj⟩
    have ei : Fin.castLE (by decide : 5≤8) i'=i := Fin.ext rfl
    have ej : Fin.castLE (by decide : 4≤8) j'=j := Fin.ext rfl
    simpa only [ei,ej,normBasis25R_real] using b_mHigh_basis_products u i' j'
  | zero_left => simp
  | zero_right => simp
  | add_left x y z hx hy hz h₁ h₂ => rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  | add_right x y z hx hy hz h₁ h₂ => rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
  | smul_left r x y hx hy h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  | smul_right r x y hx hy h => rw [mul_smul_comm]; exact Submodule.smul_mem _ r h
#print axioms b_mHigh_basis_mem
#print axioms b_mHigh_basis_products
#print axioms b_mHigh_prefix_mem
#print axioms b_mHigh_prefix_products
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart6
