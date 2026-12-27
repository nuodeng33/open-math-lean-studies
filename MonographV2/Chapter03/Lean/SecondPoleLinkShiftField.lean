import SecondPoleLinkPrime
import ShiftLabel.Obstruction
import ShiftLabel.Pole
import SecondFiniteChartSupport
import SecondFinitePivotCertificate
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open MultiplicationBudget.PencilTwist MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.QuarterRank
open scoped IntermediateField.algebraAdjoinAdjoin
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000

variable {E : Type} [Field E] [CharZero E]

/-- A finite list of the original length that generates a larger
field is again independent. The residual degree above it divides
the original degree. No irreducibility of the cubic is needed here. -/
theorem shift_rank_transfer (y z : Fin 31→E) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(generated y) E)) (h : ∀ i, y i∈generated z) :
    AlgebraicIndependent ℚ z ∧ Odd (Module.finrank ↥(generated z) E) := by
  have hle : generated y≤generated z := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i,rfl⟩
    exact h i
  have hd := IntermediateField.finrank_dvd_of_le_left hle
  have hz : Odd (Module.finrank ↥(generated z) E) := by
    by_contra hn
    have he := Nat.not_odd_iff_even.mp hn
    exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr ((even_iff_two_dvd.mp he).trans hd))
  have hpos : 0<Module.finrank ↥(generated z) E := by
    obtain ⟨k,hk⟩ := hz
    omega
  let _ : FiniteDimensional (generated z) E := FiniteDimensional.of_finrank_pos hpos
  let _ : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (Set.range z)) E :=
    Algebra.IsAlgebraic.of_finite (generated z) E
  let _ : Algebra.IsAlgebraic (Algebra.adjoin ℚ (Set.range z)) E :=
    Algebra.IsAlgebraic.trans (Algebra.adjoin ℚ (Set.range z)) (IntermediateField.adjoin ℚ (Set.range z)) E
  exact ⟨(Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ z
    hy.cardinalMk_le_trdeg).1,hz⟩

def shiftIndex : Fin 41→Fin 31 :=
  ![0,0,0,0,0,0,0,0,0,0,30,29,27,28,25,26,23,24,22,21,0,
    1,2,3,17,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20]

theorem shift_label_lt (j : Label) : j.val<41 := by
  have h := j.property
  simp only [marked,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  omega

def shiftEmbedding : Label ↪ Fin 31 where
  toFun j := shiftIndex ⟨j.val,shift_label_lt j⟩
  inj' := by
    have h : ∀ i j : Fin 41, marked i.val=true → marked j.val=true →
        shiftIndex i=shiftIndex j → i=j := by decide +kernel
    intro i j he
    have e := h ⟨i.val,shift_label_lt i⟩ ⟨j.val,shift_label_lt j⟩ i.property j.property he
    exact Subtype.ext (congrArg Fin.val e)

def shiftRatio (y : Fin 31→E) := y 29/24

def shiftLabels (y : Fin 31→E) (d : E) (i : Fin 31) :=
  if i=17 then d else if i=29 then y 29
  else if i=27 then y 27/shiftRatio y-21*y 30
  else if i.val%2=1 then y i/shiftRatio y else y i

def shiftCubicRest : RP := rawResidue2.filter (fun c => c.1 != 64^37)

theorem shift_eliminate (x : ℕ→E) (hx : evalR 41 x rawResidue2=0)
    (K : IntermediateField ℚ E) (h : ∀ i : Label, x i.val∈K) : x 37∈K := by
  let S := (Finset.range 41).filter (fun i => marked i=true)
  have hs (j : ℕ) (hj : j∈S) : x j∈K := h ⟨j,(Finset.mem_filter.mp hj).2⟩
  have hv := secondRowSupport_mem K S x hs 41 shiftCubicRest (by unfold S;decide +kernel)
  rw [show rawResidue2=mergeRat shiftCubicRest (secondChartVar 37) by decide +kernel,
    evalR_merge,secondChartVar_eval _ _ (by decide),add_comm] at hx
  rw [eq_neg_of_add_eq_zero_left hx]
  exact K.neg_mem hv

/-- Undoing the common odd-coordinate normalization and the translated
Y27 is elementary in the enlarged field. The coefficient of Y17 in
row 2 is one, so d may replace precisely that original label. -/
theorem shift_replace_labels (y : Fin 31→E) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(generated y) E)) (d : E) (x : ℕ→E)
    (hxy : ∀ i : Label, shiftLabels y d (shiftEmbedding i) = x i.val)
    (h17 : x 37=y 17/shiftRatio y)
    (hx : evalR 41 x rawResidue2=0) :
    AlgebraicIndependent ℚ (shiftLabels y d) ∧
      Odd (Module.finrank ↥(generated (shiftLabels y d)) E) := by
  let z := shiftLabels y d
  let K := generated z
  have hm (i : Fin 31) : z i∈K := IntermediateField.subset_adjoin _ _ (Set.mem_range_self i)
  have hd : shiftRatio y≠0 := div_ne_zero (hy.ne_zero 29) (by norm_num)
  have hw : shiftRatio y∈K := by
    have h29 : y 29∈K := hm 29
    exact K.div_mem h29 (natCast_mem K 24)
  have recover (a : E) (h : a/shiftRatio y∈K) : a∈K := by
    have H := K.mul_mem h hw
    rwa [div_mul_cancel₀ _ hd] at H
  have h37 : x 37∈K := shift_eliminate x hx K (fun i => by rw [←hxy i];exact hm _)
  refine shift_rank_transfer y z hy ho ?_
  intro i
  by_cases h : i=17
  · subst i
    rw [h17] at h37
    exact recover _ h37
  by_cases h' : i=27
  · subst i
    have hl : y 27/shiftRatio y-21*y 30∈K := hm 27
    have h30 : y 30∈K := hm 30
    apply recover
    have hh := K.add_mem hl (K.mul_mem (show (21:E)∈K from natCast_mem K 21) h30)
    rwa [sub_add_cancel] at hh
  by_cases h29 : i=29
  · subst i
    exact hm 29
  have hi := hm i
  unfold z shiftLabels at hi
  rw [ite_eq_right h,ite_eq_right h29,ite_eq_right h'] at hi
  by_cases hodd : i.val%2=1
  · rw [ite_eq_left hodd] at hi
    exact recover _ hi
  rwa [ite_eq_right hodd] at hi

theorem shift_rows_impossible (y : Fin 31→E) (hy : AlgebraicIndependent ℚ y)
    (ho : Odd (Module.finrank ↥(generated y) E)) (d : E) (x : ℕ→E)
    (hxy : ∀ i : Label, shiftLabels y d (shiftEmbedding i) = x i.val)
    (h17 : x 37=y 17/shiftRatio y)
    (hx : Vanishing x ∨ PoleRows x) : False := by
  have h₂ : evalR 41 x rawResidue2=0 := by
    rcases hx with h|h
    · exact h.h2
    rw [←show poleHead 0 rawResidue2=rawResidue2 from by decide +kernel]
    exact h.h2
  obtain ⟨h,ht⟩ := shift_replace_labels y hy ho d x hxy h17 h₂
  rcases hx with h'|h'
  · exact bounded_rows_excluded _ h shiftEmbedding x hxy ht h'
  exact pole_rows_excluded _ h shiftEmbedding x hxy h'

#print axioms shift_rank_transfer
#print axioms shiftIndex
#print axioms shift_label_lt
#print axioms shiftEmbedding
#print axioms shiftRatio
#print axioms shiftLabels
#print axioms shiftCubicRest
#print axioms shift_eliminate
#print axioms shift_replace_labels
#print axioms shift_rows_impossible
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
