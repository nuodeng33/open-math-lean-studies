import FirstSourceDimension
import JointSourceDimension
import JointFreeReadouts

/-! The actual 31-coordinate maps. In the joint incidence we remove the
two free coordinates 11 and 12 by varying them independently. The original
mixed rows are retained as well as both first directions. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Set QuarterRank
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

open StagesB
variable {E : Type} [Field E] [CharZero E]

structure JointIncidence (z : Source E) : Prop where
  second : ZeroRows z
  first : ZeroRows (exchange z)
  second_ne : ¬ (z 23 = 0 ∧ z 24 = 0 ∧ z 25 = 0)
  first_ne : ¬ (z 15 = 0 ∧ z 16 = 0 ∧ z 17 = 0)

theorem JointIncidence.move {z : Source E} (h : JointIncidence z) {a : ℕ} (ha : a = 11 ∨ a = 12) :
    JointIncidence (freeAt z a) := by
  have hi := (algebraMap E (RatFunc E)).injective
  have back (i : Fin 31) (h₁ : 13 ≤ i.val) (h₂ : freeAt z a i = 0) : z i = 0 := by
    apply hi
    rw [←free_high z ha h₁,h₂,map_zero]
  constructor
  · exact move_rows z a ha h.second
  · rw [free_exchange z ha]
    exact move_rows _ a ha h.first
  · rintro ⟨x,y,f⟩
    exact h.second_ne ⟨back 23 (by decide) x,back 24 (by decide) y,back 25 (by decide) f⟩
  rintro ⟨x,y,f⟩
  exact h.first_ne ⟨back 15 (by decide) x,back 16 (by decide) y,back 17 (by decide) f⟩

theorem JointIncidence.five {z : Source E} (h : JointIncidence z) :
    trRank (firstSlots 11 z) ≤ 5 := by
  apply at_most (n:=5)
  intro hi
  have h7 := add_parameter z (n:=6) (k:=11) (by decide) hi
  have h8 := add_parameter _ (n:=7) (k:=12) (by decide) h7
  have m := (h.move (Or.inl rfl)).move (Or.inr rfl)
  have hle := joint_source_with_low _ m.second m.first m.second_ne m.first_ne
  exact (by decide : ¬ (8:ℕ∞) ≤ 7) (h8.trans hle)

theorem joint_source_bound (z : Source E)
    (hz : ∀ i : Fin 31, i.val % 4 ≠ 0 → H z i = 0)
    (nz₁ : ∃ i : Fin 31, FirstRank.OddSlot i ∧ z i ≠ 0)
    (nz₂ : ∃ i : Fin 31, 21 ≤ i.val ∧ z i ≠ 0) :
    trRank (firstSlots 11 z) ≤ 5 ∧ trRank (firstSlots 13 z) ≤ 7 := by
  have e : ∀ i : Fin 15, (oddIndex i).val % 4 ≠ 0 ∧ (dstSwap (oddIndex i)).val % 4 ≠ 0 := by
    decide +kernel
  have h₂ : ZeroRows z := by
    apply zeroRows_of_oddOut
    rw [oddOut_original]
    exact funext fun i => hz _ (e i).1
  have h₁ : ZeroRows (exchange z) := by
    apply zeroRows_of_oddOut
    rw [oddOut_original,H_exchange]
    exact funext fun i => hz _ (e i).2
  have n₂ : ¬ (z 23 = 0 ∧ z 24 = 0 ∧ z 25 = 0) := by
    rintro ⟨m,n,f⟩
    obtain ⟨i,hi,hne⟩ := nz₂
    exact hne (free_odd_zero z h₂ m n f i hi)
  have n₁ : ¬ (z 15 = 0 ∧ z 16 = 0 ∧ z 17 = 0) := by
    rintro ⟨m,n,f⟩
    obtain ⟨i,hi,hne⟩ := nz₁
    have hs : ∀ a, FirstRank.OddSlot a → 21 ≤ (srcSwap a).val := by decide +kernel
    have he := free_odd_zero (exchange z) h₁ m n f (srcSwap i) (hs i hi)
    rw [exchange,Function.comp_apply,src_twice] at he
    exact hne he
  have h : JointIncidence z := ⟨h₂,h₁,n₂,n₁⟩
  exact ⟨h.five,joint_source_with_low z h₂ h₁ n₂ n₁⟩

def firstFixed (z : Source E) : Set E := {x | ∃ i, ¬ FirstRank.OddSlot i ∧ z i = x}

/-- Projection to the 21 coordinates of the fixed source, without padded zeros. -/
theorem first_projected_bound (z : Source E)
    (hz : ∀ i, G₀ z (FirstRank.oddIndex i) = 0)
    (nz : ∃ i, FirstRank.OddSlot i ∧ z i ≠ 0) :
    trRank (firstFixed z) ≤ 15 := by
  have sub : firstFixed z ⊆ range (FirstRank.frame (FirstRank.source z)) := by
    rintro _ ⟨i,hi,rfl⟩
    refine ⟨i,?_⟩
    fin_cases i <;> first | rfl | exact (hi (by decide)).elim
  exact ((AlgebraicIndependent.matroid ℚ E).eRk_mono sub).trans (first_source_bound z hz nz)

#print axioms JointIncidence.move
#print axioms JointIncidence.five
#print axioms joint_source_bound
#print axioms first_projected_bound
end
end MultiplicationBudget.BReflection.SourceDimension
