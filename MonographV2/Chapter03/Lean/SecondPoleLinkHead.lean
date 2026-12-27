import StagesB.Exchange
import StagesB.Scale
import QuarterRankPhysicalFinal

/-! The fixed 16-label case and the precise 8-label residual incidence. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.StagesB OrderedB AffineB
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000

open MultiplicationBudget.BReflection.QuarterRank

def baseIndex (i : Fin 8) : Fin 31 := ⟨4*i.val,by omega⟩

theorem baseIndex_inj : Function.Injective baseIndex := by
  intro i j he
  have h := congrArg Fin.val he
  change 4*i.val=4*j.val at h
  exact Fin.ext (by omega)

theorem src_switched : ∀ i, src₁ i % 2 = 1 → 21 ≤ (srcSwap i).val := by decide +kernel
theorem src_second : ∀ i, color i = 2 → 21 ≤ i.val := by decide +kernel
theorem first_switched : ∀ i, dst₁ (dstSwap (fixedIndex i)) % 2 = 0 := by decide +kernel
theorem second_switched : ∀ i, dst₁ (dstSwap (oddIndex i)) % 2 = 1 := by decide +kernel
theorem second_index : ∀ i, dst₂ (oddIndex i) % 2 = 1 := by decide +kernel
theorem base_index : ∀ i, dst₁ (baseIndex i) % 2 = 0 ∧ dst₂ (baseIndex i) % 2 = 0 := by decide +kernel

variable {E : Type} [Field E] [CharZero E] [Algebra ℚ E] (u y : Labels E)

omit [CharZero E] [Algebra ℚ E] in
theorem switched_zero (a : E)
    (hu : H u = scale dst₂ a (scale dst₁ 0 y)) :
    ∀ i : Fin 15, H (exchange u) (oddIndex i) = 0 := by
  intro i
  rw [H_exchange,Function.comp_apply,hu,scale,scale,second_switched,pow_one,mul_zero,zero_mul]

/-- If the second direction survives, exchanging columns puts the 16 independent
labels exactly in the fixed slots of the original normal-rank theorem. -/
theorem retained_impossible (hy : AlgebraicIndependent ℚ y)
    (hu : H u = scale dst₂ 1 (scale dst₁ 0 y))
    (hp : ∃ j, src₁ j % 2 = 1 ∧ u j = 1) : False := by
  have hs : Function.Injective dstSwap := Function.LeftInverse.injective dst_twice
  have hf : (fun i => H (exchange u) (fixedIndex i)) = y ∘ dstSwap ∘ fixedIndex := by
    funext i
    rw [H_exchange,Function.comp_apply,hu,scale_one,scale,first_switched,pow_zero,mul_one]
    rfl
  have hi : AlgebraicIndependent ℚ (fun i => H (exchange u) (fixedIndex i)) := by
    rw [hf]
    exact hy.comp (dstSwap ∘ fixedIndex) (hs.comp fixedIndex_inj)
  have hz := original_H_normal_rank (exchange u) hi (switched_zero u y 1 hu)
  obtain ⟨j,hj,h⟩ := hp
  have hh := hz (srcSwap j) (src_switched j hj)
  rw [exchange,Function.comp_apply,src_twice,h] at hh
  exact one_ne_zero hh

/-- Both pure-degree triples must be nonzero, even if the selected first pivot
initially came from one of the last two mixed coordinates. -/
def jointRows (z : Labels E) : Prop :=
  AlgebraicIndependent ℚ (H z ∘ baseIndex) ∧ ZeroRows z ∧ ZeroRows (exchange z) ∧
    ¬ (z 23 = 0 ∧ z 24 = 0 ∧ z 25 = 0) ∧
    ¬ (z 15 = 0 ∧ z 16 = 0 ∧ z 17 = 0)

theorem lost_joint (hy : AlgebraicIndependent ℚ y)
    (hu : H u = scale dst₂ 0 (scale dst₁ 0 y))
    (hp : ∃ j, src₁ j % 2 = 1 ∧ u j = 1)
    (hq : ∃ j, color j = 2 ∧ u j = 1) : jointRows u := by
  have hz : ZeroRows u := by
    apply zeroRows_of_oddOut
    rw [oddOut_original]
    funext i
    rw [hu,scale,second_index,pow_one,mul_zero]
    rfl
  have hx : ZeroRows (exchange u) := by
    apply zeroRows_of_oddOut
    rw [oddOut_original]
    exact funext (switched_zero u y 0 hu)
  refine ⟨?_,hz,hx,?_,?_⟩
  · have eq : H u ∘ baseIndex = y ∘ baseIndex := by
      funext i
      rw [Function.comp_apply,hu,scale,scale,(base_index i).1,(base_index i).2,pow_zero,mul_one,mul_one]
      rfl
    rw [eq]
    exact hy.comp baseIndex baseIndex_inj
  · rintro ⟨ha,hb,hc⟩
    obtain ⟨j,hj,h⟩ := hq
    exact one_ne_zero (h.symm.trans (free_odd_zero u hz ha hb hc j (src_second j hj)))
  rintro ⟨ha,hb,hc⟩
  obtain ⟨j,hj,h⟩ := hp
  have hh := free_odd_zero (exchange u) hx ha hb hc (srcSwap j) (src_switched j hj)
  rw [exchange,Function.comp_apply,src_twice,h] at hh
  exact one_ne_zero hh

#print axioms baseIndex
#print axioms baseIndex_inj
#print axioms src_switched
#print axioms src_second
#print axioms first_switched
#print axioms second_switched
#print axioms second_index
#print axioms base_index
#print axioms switched_zero
#print axioms retained_impossible
#print axioms jointRows
#print axioms lost_joint
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
