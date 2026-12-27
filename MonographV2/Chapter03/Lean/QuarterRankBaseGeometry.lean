import QuarterRankMatrix
namespace MultiplicationBudget.BReflection.QuarterRank
open Set Matrix
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
variable {E:Type} [Field E] [CharZero E] [Algebra ℚ E]

/-- Exact number of available base labels after deleting solved coordinates. -/
def exceptSet (b:Fin 10→E) (I:Finset (Fin 10)) : Finset E := by
  classical
  exact (Finset.univ\I).image b
abbrev exceptField (b:Fin 10→E) (I:Finset (Fin 10)) := IntermediateField.adjoin ℚ (exceptSet b I : Set E)
omit [CharZero E] in
lemma except_known (b:Fin 10→E) (I:Finset (Fin 10)) {i:Fin 10} (hi:i∉I) : b i∈exceptField b I := by
  classical
  apply IntermediateField.subset_adjoin
  change b i∈(Finset.univ\I).image b
  exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
omit [CharZero E] in
lemma except_rank (b:Fin 10→E) (I:Finset (Fin 10))
    (h:∀ i,b i∈exceptField b I) : trRank (range b)≤((10-I.card:ℕ):ℕ∞) := by
  classical
  let M:=AlgebraicIndependent.matroid ℚ E
  have hc:range b⊆M.closure (exceptSet b I:Set E) := by rintro _ ⟨i,rfl⟩;exact adjoin_in_closure (h i)
  have H:=M.eRk_mono hc
  rw [M.eRk_closure_eq] at H
  have hc' : (exceptSet b I).card≤10-I.card := by
    have := Finset.card_image_le (f:=b) (s:=Finset.univ\I)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I),Finset.card_univ,Fintype.card_fin] at this
    simpa [exceptSet] using this
  refine H.trans ((M.eRk_le_encard _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hc'

omit [CharZero E] in
lemma update_mem (K:IntermediateField ℚ E) (b:Fin 10→E) (i:Fin 10)
    (h:∀ j,j≠i→b j∈K) : ∀ j,Function.update b i 0 j∈K := by
  intro j
  by_cases e:j=i
  · simp [e]
  · simpa [Function.update_of_ne e] using h j e

-- Use only the 2x2 minors required for the direct triangular codimension-two argument.
def minor01 (b:Fin 10→E) := rankB b 0 0*rankB b 1 1-rankB b 0 1*rankB b 1 0
def minor02 (b:Fin 10→E) := rankB b 0 0*rankB b 1 2-rankB b 0 2*rankB b 1 0
def tSlope (b:Fin 10→E) := -4*b 0*(-2*b 0+4*b 8-4*b 4)-4*rankB b 0 2

omit [CharZero E] in
lemma minor01_affine_b (b:Fin 10→E) :
    minor01 b=minor01 (Function.update b 1 0)+4*b 0*b 1 := by
  unfold minor01
  conv_lhs => rw [B11_affine1,B00_indep1,B01_indep1,B10_indep1]
  rw [B00_form (Function.update b 1 0)]
  simp [Function.update]
  ring
omit [CharZero E] in
lemma minor02_indep_b (b:Fin 10→E) : minor02 b=minor02 (Function.update b 1 0) := by
  unfold minor02
  conv_lhs => rw [B00_indep1,B12_indep1,B02_indep1,B10_indep1]
omit [CharZero E] in
lemma tSlope_indep_b (b:Fin 10→E) : tSlope b=tSlope (Function.update b 1 0) := by
  unfold tSlope
  rw [←B02_indep1]
  simp [Function.update]
omit [CharZero E] in
lemma tSlope_indep_t (b:Fin 10→E) : tSlope b=tSlope (Function.update b 6 0) := by
  unfold tSlope
  rw [←B02_indep6]
  simp [Function.update]
omit [CharZero E] in
lemma tSlope_affine_k (b:Fin 10→E) : tSlope b=tSlope (Function.update b 3 0)-8*b 3 := by
  unfold tSlope
  conv_lhs => rw [B02_affine3]
  simp [Function.update]
  ring
omit [CharZero E] in
lemma minor02_affine_t (b:Fin 10→E) :
    minor02 b=minor02 (Function.update b 6 0)+tSlope b*b 6 := by
  unfold minor02 tSlope
  conv_lhs => rw [B12_affine6,B10_affine6,B00_indep6,B02_indep6]
  rw [B00_form (Function.update b 6 0),←B02_indep6]
  simp [Function.update]
  ring

omit [CharZero E] in
lemma minor01_mem (K:IntermediateField ℚ E) (b:Fin 10→E) (hb:∀ i,b i∈K) : minor01 b∈K :=
  K.sub_mem (K.mul_mem (rankB_base K b hb _ _) (rankB_base K b hb _ _)) (K.mul_mem (rankB_base K b hb _ _) (rankB_base K b hb _ _))
omit [CharZero E] in
lemma minor02_mem (K:IntermediateField ℚ E) (b:Fin 10→E) (hb:∀ i,b i∈K) : minor02 b∈K :=
  K.sub_mem (K.mul_mem (rankB_base K b hb _ _) (rankB_base K b hb _ _)) (K.mul_mem (rankB_base K b hb _ _) (rankB_base K b hb _ _))
omit [CharZero E] in
lemma tSlope_mem (K:IntermediateField ℚ E) (b:Fin 10→E) (hb:∀ i,b i∈K) : tSlope b∈K := by
  unfold tSlope
  exact K.sub_mem (K.mul_mem (K.mul_mem (by simp) (hb 0)) (K.sub_mem (K.add_mem (K.mul_mem (by simp) (hb 0)) (K.mul_mem (by simp) (hb 8))) (K.mul_mem (by simp) (hb 4)))) (K.mul_mem (by simp) (rankB_base K b hb _ _))

/-- Rank zero base: three independent coordinates eliminated exactly. -/
theorem base_rank0 (b:Fin 10→E) (h:rankB b=0) : trRank (range b)≤7 := by
  let I:Finset (Fin 10):={0,1,6}
  let K:=exceptField b I
  have known : ∀ i, i∉I→b i∈K:=fun i hi=>except_known b I hi
  have ha:b 0=0 := by
    have H:=congrFun (congrFun h 0) 0
    change rankB b 0 0=0 at H
    rw [B00_form] at H
    exact (mul_eq_zero.mp H).resolve_left (by norm_num)
  have hbt:∀ i,i≠1→i≠6→b i∈K := by
    intro i h1 h6;by_cases h0:i=0
    · simp [h0,ha]
    · apply known; simp [I,h0,h1,h6]
  let z:=Function.update (Function.update b 6 0) 1 0
  have hz:∀ i,z i∈K:=by
    intro i;by_cases h1:i=1
    · simp [z,h1]
    by_cases h6:i=6
    · simp [z,h6]
    simpa [z,Function.update_of_ne h1,Function.update_of_ne h6] using hbt i h1 h6
  have ht:b 6∈K:=by
    have H:=congrFun (congrFun h 1) 0
    change rankB b 1 0=0 at H
    rw [B10_affine6,B10_indep1 (Function.update b 6 0)] at H
    exact affine_mem K (a:=4) (b:=rankB z 1 0) (by simp) (rankB_base K z hz _ _) (by norm_num) (by simpa only [add_comm] using H)
  have hb:b 1∈K:=by
    have hz1:∀ i,Function.update b 1 0 i∈K := update_mem K b 1 (by intro i hi;by_cases ht':i=6;simpa [ht'] using ht;exact hbt i hi ht')
    have H:=congrFun (congrFun h 2) 0
    change rankB b 2 0=0 at H
    rw [B20_affine1] at H
    exact affine_mem K (a:=-1) (b:=rankB (Function.update b 1 0) 2 0) (by simp) (rankB_base K _ hz1 _ _) (by norm_num) (by simpa only [add_comm] using H)
  have H:=except_rank b I (by intro i;by_cases h1:i=1;simpa [h1] using hb;by_cases h6:i=6;simpa [h6] using ht;exact hbt i h1 h6)
  simpa [I] using H

#print axioms base_rank0
end
end MultiplicationBudget.BReflection.QuarterRank
