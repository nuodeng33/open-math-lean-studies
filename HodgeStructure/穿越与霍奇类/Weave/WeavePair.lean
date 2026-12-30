import WeaveExact

namespace FiniteHodge
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
variable {B C : Type*} [DecidableEq B]

def copies (b : I → B) (x : B) : ℤ := ∑ i, if b i = x then (1:ℤ) else 0
def side (b : I → B) (i : I × Bool) := (b i.1,i.2)
def tag (f : I → C) (i : I × Bool) := f i.1
def witness (b : I → B) (x : B) (i : I × Bool) : ℤ :=
  if b i.1 = x then (if i.2 then 1 else -1) else 0

omit [Fintype I] in
theorem straight (b : I → B) (x : B) : flatOn (side b) (witness b x) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  simp only [side,Prod.mk.injEq] at he
  simp only [witness,he.1,he.2]

theorem zeroTotal (b : I → B) (x : B) :
    (∑ i, witness b x i) = 0 := by
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  rw [Fintype.sum_bool]
  by_cases h : b i = x <;> simp [witness,h]

theorem twiceCopies (b : I → B) (x : B) :
    size (witness b x) = 2 * copies b x := by
  unfold size copies
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  by_cases h : b i = x <;> simp [witness,h]

omit [Fintype I] in
theorem witnessUses (b : I → B) (f : I → C) (s : Set C) (i : I)
    (h : ∀ j, b j = b i → f j ∈ s) : uses (Within (tag f) s) (witness b (b i)) := by
  constructor
  · intro e
    simpa [witness] using congrFun e (i,true)
  · rintro ⟨j,o⟩ hj
    change f j ∉ s at hj
    exact ite_eq_right (show b j ≠ b i from fun he => hj (h j he))

theorem plusMinus (t : I → ℤ) (hz : ∑ i, t i = 0)
    (c : ℤ) : (∑ i, (|t i|+c*t i)) = size t := by
  rw [sum_add_distrib,←mul_sum,hz,mul_zero,add_zero]
  rfl

end
end FiniteHodge
