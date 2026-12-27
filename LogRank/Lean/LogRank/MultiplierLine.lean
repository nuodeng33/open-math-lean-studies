module

public import LogRank.BinaryCardinality

/-!
Adjoining a single multiplier costs at most a factor two in the
weighted count. Work with spans of arbitrary finite sets, allowing
dependencies among the chosen functions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BinaryGrowth

open ProductGrowth Paired Module Finset
variable {X : Type} [Fintype X] {V W L : Space X}

def layer (V L : Space X) := fun i : ℕ => dim ((1 ⊔ V)^i * L)

omit [Fintype X] in
theorem more_power (V W : Space X) (i : ℕ) :
    (V ⊔ W)^(i+1) ≤ V^(i+1) ⊔ W*(V ⊔ W)^i := by
  induction i with
  | zero => rw [pow_one,pow_one,pow_zero,mul_one]
  | succ i ih =>
    rw [pow_succ' (V ⊔ W) (i+1),Submodule.sup_mul,pow_succ' V (i+1)]
    apply sup_le _ le_sup_right
    apply (prod_le le_rfl ih).trans
    rw [Submodule.mul_sup,← mul_assoc V W,mul_comm V W,mul_assoc W]
    exact sup_le_sup le_rfl (prod_le le_rfl (by
      rw [pow_succ']; exact prod_le le_sup_left le_rfl))

theorem new_line (V L : Space X) (v : X → ℝ) (i : ℕ) :
    layer (V ⊔ line v) L (i+1) ≤ layer V L (i+1)+ layer (V ⊔ line v) L i := by
  have hs : dim (line v) ≤ 1 := by
    simpa only [sup_of_le_right bot_le,dim_bot,zero_add] using
      dim_extend (⊥ : Space X) v
  unfold layer
  rw [← sup_assoc]
  apply (ProductGrowth.mono (prod_le (more_power (1 ⊔ V) (line v) i)
    (le_refl L))).trans
  rw [Submodule.sup_mul,mul_assoc (line v)]
  refine (dim_sup _ _).trans (Nat.add_le_add_left ?_ _)
  apply (dim_mul _ _).trans
  exact (Nat.mul_le_mul_right _ hs).trans_eq (one_mul _)

theorem line_weight (V L : Space X) (v : X → ℝ) (k : ℕ) :
    weight (layer (V ⊔ line v) L) (k+1) ≤ weight (layer V L) (k+1) +
      weight (layer (V ⊔ line v) L) k :=
  split_upper (by simp [layer]) (new_line V L v) k

end LogRank.BinaryGrowth
