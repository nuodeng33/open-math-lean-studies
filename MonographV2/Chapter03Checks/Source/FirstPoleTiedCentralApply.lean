import FirstPoleTiedCentralPoint
import FirstPoleTiedCentralImage
import FirstPoleTiedCentralTransfer
import FirstPoleTiedCentralMove
import FirstPoleTiedRowOps

/-! Specialize all nine equations at the same pair of displacement parameters. Multiplication by nine cancels the extra factor 162 modulo 31. -/
namespace MultiplicationBudget.BReflection.Balanced.Compensated
noncomputable section
set_option maxRecDepth 96000
set_option maxHeartbeats 25000000

open Sparse

variable {K : Type} [Field K] [CharP K 31]

theorem Limit.recovered {z : State K} {β ℓ : K} (h : Limit z β ℓ) :
    Recovered z β ℓ := by
  have ht := trim_ok z h.x h.left h.right
  have v : z.ev []=0 := rfl
  intro i
  fin_cases i
  · change z.ev outA0+β*z.ev []+ℓ*z.ev []=0
    rw [short0 z ht,v,mul_zero,mul_zero,add_zero,add_zero]
    exact h.vanish 0
  · change z.ev outA1+β*z.ev []+ℓ*z.ev []=0
    rw [short1 z ht,v,mul_zero,mul_zero,add_zero,add_zero]
    exact h.vanish 1
  · change z.ev outA2+β*z.ev []+ℓ*z.ev []=0
    rw [short2 z ht,v,mul_zero,mul_zero,add_zero,add_zero]
    exact h.vanish 2
  · change z.ev outA3+β*z.ev []+ℓ*z.ev []=0
    rw [short3 z ht,v,mul_zero,mul_zero,add_zero,add_zero]
    exact h.origin
  · change z.ev outA4+β*z.ev outB4+ℓ*z.ev []=0
    rw [short4 z ht,extra4 z,v,mul_zero,add_zero]
    linear_combination h.fourth
  · change z.ev outA5+β*z.ev outB5+ℓ*z.ev []=0
    rw [short5 z ht,extra5 z h.x,v,mul_zero,add_zero]
    linear_combination h.seventh
  · change z.ev outA6+β*z.ev outB6+ℓ*z.ev outC6=0
    rw [matchRow6 z β ℓ ht]
    exact h.last 0
  · change z.ev outA7+β*z.ev outB7+ℓ*z.ev outC7=0
    rw [matchRow7 z β ℓ ht]
    exact h.last 1
  · change z.ev outA8+β*z.ev outB8+ℓ*z.ev outC8=0
    rw [matchRow8 z β ℓ ht h.disp]
    exact h.last 2

theorem clean_output (j : Fin 9) :
    clean (outA j)=true ∧ clean (outB j)=true ∧ clean (outC j)=true := by
  fin_cases j <;> decide +kernel

def output (j : Fin 9) :=
  (outA j).map rearrange ++ Central.variableTimes 5 ((outB j).map rearrange) ++
    Central.variableTimes 7 ((outC j).map rearrange)

theorem output_zero {z : State K} {β ℓ : K} (h : Limit z β ℓ) (j : Fin 9) :
    evalTerms (output j) (columns z β ℓ)=0 := by
  obtain ⟨a,b,c⟩ := clean_output j
  rw [output,Central.joined,Central.joined,Central.raised,Central.raised,
    move_list z β ℓ _ a,move_list z β ℓ _ b,move_list z β ℓ _ c]
  exact h.recovered j

def ready (j : Fin 9) : List Term :=
  if 6≤j.val then Central.multiple 9 (output j) else output j

theorem ready_zero {z : State K} {β ℓ : K} (h : Limit z β ℓ) (j : Fin 9) :
    evalTerms (ready j) (columns z β ℓ)=0 := by
  unfold ready
  split
  · rw [Central.multiplied,output_zero h,mul_zero]
  exact output_zero h j

#print axioms Limit.recovered
#print axioms clean_output
#print axioms output_zero
#print axioms ready_zero
end
end MultiplicationBudget.BReflection.Balanced.Compensated
