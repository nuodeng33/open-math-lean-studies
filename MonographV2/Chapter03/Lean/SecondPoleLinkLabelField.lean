import SecondPoleLinkHead
import QuarterRankOneGeometry
import QuarterRankSmallTwo
import QuarterRankSmallThree
import SecondPoleLinkElimination

/-! The eight surviving base outputs exclude a pure last direction.
This uses the actual mixed rows, including their two pivot slots. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open MultiplicationBudget.BReflection.QuarterRank
open Set
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E]

theorem baseSlots (P : Fin 31 → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12) :
    ∀ i, i.val<13 → P i := by
  intro i hi
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
  · exact h11
  · exact h12
  all_goals exact absurd hi (by decide)

def baseOut (z : QuarterRank.Source E) (j : Fin 8) : E := (QuarterRank.out z).a.coeff j.val

omit [CharZero E] [Algebra ℚ E] in
theorem baseOut_original (z : QuarterRank.Source E) : baseOut z = H z ∘ baseIndex := by
  funext j
  have h : fixedIndex ⟨2*j.val,by omega⟩=baseIndex j := by
    apply Fin.ext
    change 4*(2*j.val/2)+(2*j.val)%2=4*j.val
    omega
  rw [baseOut,←fixed_even_coeff z j,fixedOut_original,Function.comp_apply]
  exact congrArg (H z) h

omit [CharZero E] [Algebra ℚ E] in
theorem even_column_congr (z x : QuarterRank.Source E)
    (h : ∀ i : Fin 31, i.val<13 → z i=x i) :
    (QuarterRank.out z).a=(QuarterRank.out x).a := by
  simp only [QuarterRank.out,MF25.BQuarterTwist.Quad.add,MF25.BQuarterTwist.Quad.originalMul,
    QuarterRank.scalar,QuarterRank.oct,QuarterRank.twelve,QuarterRank.low,
    QuarterRank.upoly,QuarterRank.vpoly,QuarterRank.rpoly]
  simp only [h _ (by decide : (0:Fin 31).val<13),
    h _ (by decide : (1:Fin 31).val<13),
    h _ (by decide : (2:Fin 31).val<13),
    h _ (by decide : (3:Fin 31).val<13),
    h _ (by decide : (4:Fin 31).val<13),
    h _ (by decide : (5:Fin 31).val<13),
    h _ (by decide : (6:Fin 31).val<13),
    h _ (by decide : (7:Fin 31).val<13),
    h _ (by decide : (8:Fin 31).val<13),
    h _ (by decide : (9:Fin 31).val<13),
    h _ (by decide : (10:Fin 31).val<13),
    h _ (by decide : (11:Fin 31).val<13),
    h _ (by decide : (12:Fin 31).val<13)]

omit [CharZero E] in
theorem even_column_mem (K : IntermediateField ℚ E) (z : QuarterRank.Source E)
    (h : ∀ i : Fin 31, i.val<13 → z i∈K) (j : Fin 8) :
    (QuarterRank.out z).a.coeff j.val ∈ K := by
  let x : QuarterRank.Source E := fun i => if i.val < 13 then z i else 0
  have eq : ∀ i : Fin 31, i.val<13 → z i=x i := by
    intro i hi
    exact (show x i=z i from ite_eq_left hi).symm
  have hx : ∀ i : Fin 31, i.val<21 → x i∈K := by
    intro i _
    by_cases hi : i.val<13
    · rw [←eq i hi]
      exact h i hi
    rw [show x i=0 from ite_eq_right hi]
    exact K.zero_mem
  rw [even_column_congr z x eq,←fixed_even_coeff x j]
  exact fixedOut_mem K x hx _


omit [CharZero E] [Algebra ℚ E] in
theorem baseOut_scale (z : QuarterRank.Source E) (a : E) :
    baseOut (oddScale a z)=baseOut z := by
  funext j
  unfold baseOut
  rw [←fixed_even_coeff (oddScale a z) j,←fixed_even_coeff z j,fixedOut_oddScale]

omit [CharZero E] [Algebra ℚ E] in
theorem baseOut_exchange (z : QuarterRank.Source E) :
    baseOut (exchange z)=baseOut z := by
  have e : ∀ i,dstSwap (baseIndex i)=baseIndex i := by decide +kernel
  rw [baseOut_original,baseOut_original,H_exchange]
  funext j
  rw [Function.comp_apply,Function.comp_apply,Function.comp_apply,e]

#print axioms even_column_congr
#print axioms even_column_mem
#print axioms baseOut_scale
#print axioms baseOut_exchange


omit [CharZero E] in
theorem eight_impossible (z : QuarterRank.Source E) (hy : AlgebraicIndependent ℚ (baseOut z))
    (p : Fin 7 → E) (hk : ∀ i : Fin 31, i.val < 13 → z i ∈ IntermediateField.adjoin ℚ (range p)) :
    False := by
  let K := IntermediateField.adjoin ℚ (range p)
  have ho (j : Fin 8) : baseOut z j ∈ K := even_column_mem K z hk j
  have h := (readout_rank hy ho).trans (rank_range_le p)
  exact (by decide : ¬ (8:ℕ∞) ≤ 7) h


#print axioms baseSlots
#print axioms baseOut
#print axioms baseOut_original
#print axioms eight_impossible
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
