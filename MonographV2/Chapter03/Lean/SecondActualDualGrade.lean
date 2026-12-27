import SecondActualDualRows
import SecondFiniteGradedHigh

namespace MultiplicationBudget.BReflection.Semilinear
open Polynomial MultiplicationBudget.StagesB MultiplicationBudget.BRowBridge
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
variable {K : Type} [CommRing K]

def secondDualPure (σ : K ≃+* K) (i : ℕ) (x : DualNumber K) : Prop :=
  match i%4 with
  | 0 => x.snd=0 ∧ σ x.fst=x.fst
  | 1 => x.fst=0 ∧ σ x.snd=x.snd
  | 2 => x.snd=0 ∧ σ x.fst= -x.fst
  | _ => x.fst=0 ∧ σ x.snd= -x.snd

private theorem mod_cases (i : ℕ) : i%4=0 ∨ i%4=1 ∨ i%4=2 ∨ i%4=3 := by omega

@[local simp] private theorem dual_fst_mul (a b : DualNumber K) : (a*b).fst=a.fst*b.fst := rfl
@[local simp] private theorem dual_snd_mul (a b : DualNumber K) :
    (a*b).snd=a.fst*b.snd+a.snd*b.fst := rfl

def secondDualGrade (σ : K ≃+* K) : Grade (DualNumber K) where
  pure := secondDualPure σ
  zero i := by rcases mod_cases i with h|h|h|h <;> simp [secondDualPure,h]
  one := by simp [secondDualPure]
  add {i a b} ha hb := by
    rcases mod_cases i with h|h|h|h <;> simp only [secondDualPure,h] at ha hb ⊢ <;>
      rcases ha with ⟨a₀,a₁⟩ <;> rcases hb with ⟨b₀,b₁⟩ <;>
      simp [a₀,b₀,a₁,b₁,add_comm,neg_add_rev]
  neg {i a} ha := by
    rcases mod_cases i with h|h|h|h <;> simp only [secondDualPure,h] at ha ⊢ <;>
      rcases ha with ⟨a₀,a₁⟩ <;> simp [a₀,a₁]
  mul {i j a b} ha hb := by
    rcases mod_cases i with hi|hi|hi|hi <;> rcases mod_cases j with hj|hj|hj|hj
    all_goals
      simp only [secondDualPure,hi,hj] at ha hb
      rw [secondDualPure,Nat.add_mod i j 4,hi,hj]
      rcases ha with ⟨a₀,a₁⟩
      rcases hb with ⟨b₀,b₁⟩
      simp [a₀,b₀,a₁,b₁]
  period {i j a} he h := by simpa only [secondDualPure,←he] using h

private theorem slots_C (a : K) : twoSlots (C a) = (⟨a,0⟩ : DualNumber K) := by
  apply Prod.ext
  · change (C a).coeff 0 = a
    simp
  · change (C a).coeff 1 = 0
    simp

private theorem slots_X (a : K) : twoSlots (C a*X) = (⟨0,a⟩ : DualNumber K) := by
  apply Prod.ext
  · change (C a * X).coeff 0 = 0
    rw [coeff_C_mul, coeff_X_zero, mul_zero]
  · change (C a * X).coeff 1 = a
    rw [coeff_C_mul, coeff_X_one, mul_one]

theorem actual_secondDual_aligned :
    Aligned (secondDualGrade (fractionSign P31)) secondOriginalDualSource := by
  intro i
  change secondDualPure (fractionSign P31) (color i)
    (twoSlots (C (trueNormalized i * trueParam^(color i/2%2)) * X^(color i%2)))
  have hc : color i=0 ∨ color i=1 ∨ color i=2 ∨ color i=3 := by have := color_lt i;omega
  rcases hc with h|h|h|h <;> rw [h] <;>
    simp only [Nat.reduceDiv, Nat.reduceMod, pow_zero, pow_one, mul_one, slots_C, slots_X] <;>
    norm_num [secondDualPure,trueNormalized_sign,trueParam_sign]

local instance : Algebra ℚ (DualNumber PencilSource) := secondDualRatAlgebra PencilSource

theorem actual_secondDivisions_graded :
    let g := secondDualGrade (fractionSign P31)
    let Y := AffineB.F secondOriginalDualSource
    let T := AffineB.twelfth secondOriginalDualSource
    g.Good (vOf Y T) ∧ g.Good (wOf Y T) ∧ g.Good (lOf Y T) ∧ g.Good (pOf Y T) := by
  let g := secondDualGrade (fractionSign P31)
  have h := finite_high_graded_div g (AffineB.F_top _) (AffineB.twelfth_top _)
    (good_F g actual_secondDual_aligned) (good_twelfth g actual_secondDual_aligned)
  exact ⟨h.1,h.2.2.1,h.2.2.2,h.2.1⟩

#print axioms actual_secondDual_aligned
#print axioms actual_secondDivisions_graded
end
end MultiplicationBudget.BReflection.Semilinear
