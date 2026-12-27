module

public import LogRank.SlowPower

/-!
A cost which measures how many new functions are needed for a block
of multipliers after all controlled linear combinations are free.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Exceptional

open ProductGrowth Relations
variable {X T : Type} [Fintype X] [Fintype T] {V U P : Space X} {H J : ℕ}

def overhead (V P : Space X) := (V ⊔ 1)*P

def extra (V P U : Space X) := dim (overhead V P ⊔ V*U) - dim (overhead V P)

theorem size_overhead (V P : Space X) :
    dim (overhead V P) ≤ (dim V+1)*dim P :=
  (dim_mul _ _).trans (Nat.mul_le_mul_right _
    ((dim_sup _ _).trans (Nat.add_le_add_left dim_one _)))

omit [Fintype X] in
theorem overhead_one (V : Space X) (hp : 1 ≤ P) : 1 ≤ overhead V P := by
  simpa only [one_mul,overhead] using prod_le (le_sup_right : (1 : Space X) ≤ V ⊔ 1) hp

omit [Fintype X] [Fintype T] in
theorem pull_overhead (l : T → X) (V P : Space X) :
    pull l (overhead V P) = overhead (pull l V) (pull l P) := by
  rw [overhead,pull_mul,pull_sup,pull_one]
  rfl

theorem realize_extra (V P U : Space X) :
    ∃ Z : Space X, V * U ≤ overhead V P ⊔ Z ∧ dim Z = extra V P U := by
  obtain ⟨Z,hz,he⟩ := difference (le_sup_left : overhead V P ≤ overhead V P ⊔ V*U)
  exact ⟨Z,le_sup_right.trans hz.ge,by unfold extra; omega⟩

omit [Fintype X] [Fintype T] in
theorem lift_product (l : T → X) (hP : 1 ≤ P) (hU : U ≤ V) (hJ : J ≤ length H) :
    layer l (pull l P ^ J) U ≤ pull l (overhead V (P^length H)) := by
  rw [pull_overhead,pull_pow]
  have ht : 1 ≤ pull l P := (pull_one l).ge.trans (pull_le hP)
  have hm := nested ht hJ
  apply sup_le
  · simpa only [one_mul,overhead] using
      prod_le (le_sup_right : (1 : Space T) ≤ pull l V ⊔ 1) hm
  exact prod_le ((pull_le hU).trans le_sup_left) hm

omit [Fintype X] [Fintype T] in
theorem overhead_bound {A B C Z : Space T} (hC : 1 ≤ C)
    (h : A*B ≤ overhead A C ⊔ Z) (j : ℕ) :
    A*(C^j ⊔ B*C^j) ≤ overhead A (C^(j+1)) ⊔ Z*C^j := by
  rw [Submodule.mul_sup,← mul_assoc]
  apply sup_le
  · exact (prod_le (le_sup_left : A ≤ A ⊔ 1)
      (nested hC (Nat.le_succ j))).trans le_sup_left
  apply (prod_le h (le_refl _)).trans
  rw [Submodule.sup_mul,overhead,overhead,mul_assoc,pow_succ']

theorem layer_upper (l : T → X) (V U : Space X) (hP : 1 ≤ P) (j : ℕ) :
    dim (pull l V * layer l (pull l P ^ j) U) ≤
      (dim V+1)*dim (pull l P ^ (j+1)) + extra V P U * dim (pull l P ^ j) := by
  obtain ⟨Z,hz,he⟩ := realize_extra V P U
  have hx := pull_le (l := l) hz
  rw [pull_mul,pull_sup,pull_overhead] at hx
  have ht : 1 ≤ pull l P := (pull_one l).ge.trans (pull_le hP)
  apply (ProductGrowth.mono (overhead_bound ht hx j)).trans
  apply (dim_sup _ _).trans
  refine Nat.add_le_add ((size_overhead _ _).trans ?_) ((dim_mul _ _).trans ?_)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (dim_pull _ _) _)
  exact Nat.mul_le_mul_right _ ((dim_pull _ _).trans_eq he)

theorem overhead_cost (hP : Encoded P H) (hp : 0 < H) (hr : height (dim V) ≤ H) :
    dim (overhead V (P^length H)) ≤ 2^(512*H^2) := by
  have he : dim V + 1 ≤ 2^H :=
    (lt_two_height _).trans_le (Nat.pow_le_pow_right (by decide) hr)
  have hh : H ≤ H^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left _ hp
  apply ((size_overhead _ _).trans (Nat.mul_le_mul he (last_power hP hp))).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end LogRank.Exceptional
