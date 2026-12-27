module

public import LogRank.VariableLine

/-!
Degrees in the remainder space are paid two at a time. The cutoff
is an integer and each recurrence only refers to earlier layers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weighted

open BinaryGrowth ProductGrowth
variable {X : Type} {A V P E L : Space X}

def mixed (A E : Space X) : ℕ → Space X
  | 0 => 1
  | 1 => A
  | d+2 => A^(d+2) ⊔ E * mixed A E d

theorem push_one (A E : Space X) (d : ℕ) :
    A * mixed A E d ≤ mixed A E (d+1) := by
  induction d using Nat.twoStepInduction with
  | zero => simp [mixed]
  | one =>
    rw [mixed.eq_2,mixed.eq_3,pow_succ',pow_one]
    exact le_sup_left
  | more d h _ =>
    rw [mixed.eq_3 A E d,mixed.eq_3 A E (d+1),Submodule.mul_sup,
      pow_succ' A (d+2),← mul_assoc A E,mul_comm A E,mul_assoc E]
    exact sup_le_sup le_rfl (prod_le le_rfl h)

theorem push_two (A E : Space X) (d : ℕ) :
    E * mixed A E d ≤ mixed A E (d+2) := by
  rw [mixed.eq_3]
  exact le_sup_right

theorem mixed_powers (ha : 1 ≤ A) (he : V*V ≤ A*V ⊔ E)
    (hv : 1 ≤ V) (d : ℕ) : V^d ≤ mixed A E d * V := by
  induction d using Nat.twoStepInduction with
  | zero => rwa [mixed.eq_1,one_mul,pow_zero]
  | one =>
    rw [mixed.eq_2,pow_one]
    exact (one_mul V).ge.trans (prod_le ha le_rfl)
  | more d h₀ h₁ =>
    rw [show V^(d+2)=V*V*V^d by rw [← pow_two,← pow_add,add_comm 2 d]]
    apply (prod_le he le_rfl).trans
    rw [Submodule.sup_mul,mul_assoc,← pow_succ']
    apply sup_le
    · exact (prod_le le_rfl h₁).trans (by rw [← mul_assoc]; exact prod_le (push_one _ _ _) le_rfl)
    exact (prod_le le_rfl h₀).trans (by rw [← mul_assoc]; exact prod_le (push_two _ _ _) le_rfl)

def cost (P E L : Space X) := fun d => dim (mixed (1 ⊔ P) E d * L)

theorem cost_zero (P E L : Space X) : cost P E L 0 = layer P L 0 := by
  simp [cost,mixed,layer]

theorem cost_one (P E L : Space X) : cost P E L 1 = layer P L 1 := by
  simp [cost,mixed,layer]

theorem cost_step [Fintype X] (P E L : Space X) (d : ℕ) :
    cost P E L (d+2) ≤ layer P L (d+2) + cost P E ((1 ⊔ E)*L) d := by
  unfold cost layer
  rw [mixed.eq_3,Submodule.sup_mul,mul_comm E,mul_assoc (mixed _ _ _)]
  exact (dim_sup _ _).trans (Nat.add_le_add_left
    (ProductGrowth.mono (prod_le le_rfl (prod_le le_sup_right le_rfl))) _)

end LogRank.Weighted
