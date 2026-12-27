module

public import LogRank.VariableCardinality

/-!
A linear direction increases the series by at most 1/(1-z).
This estimate will also be used with z squared.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weighted

open BinaryGrowth ProductGrowth Paired Module Finset
variable {X : Type} [Fintype X] {z : ℝ}

def rate (z : ℝ) := (1-z)⁻¹

theorem rate_pos (h : z < 1) : 0 < rate z := inv_pos.mpr (sub_pos.mpr h)

theorem rate_ge (hz : 0 ≤ z) (h : z < 1) : 1 ≤ rate z := by
  rw [rate,le_inv_comm₀ zero_lt_one (sub_pos.mpr h)]
  simpa using sub_le_self (1:ℝ) hz

theorem move (h : z < 1) {x y : ℝ} (he : x ≤ y + z*x) : x ≤ rate z * y := by
  rw [rate,le_inv_mul_iff₀ (sub_pos.mpr h)]
  linarith

omit [Fintype X] in
theorem begin_bound (L : Space X) (hz : 0 ≤ z) (h : z < 1) (k : ℕ) :
    value z (layer ⊥ L) k ≤ rate z * dim L := by
  cases k with
  | zero =>
    simp only [value,layer,pow_zero,one_mul]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (rate_ge hz h)
  | succ k =>
    apply move h
    have he : (fun i => layer (⊥ : Space X) L (i+1)) = layer ⊥ L := by
      funext i
      simp [layer]
    have ha := offset z (layer ⊥ L) k
    rw [he,show layer ⊥ L 0 = dim L by simp [layer]] at ha
    exact ha.le.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (inc hz _ _) hz))

theorem next_line (V L : Space X) (v : X → ℝ) (hz : 0 ≤ z) (h : z < 1) (k : ℕ) :
    value z (layer (V ⊔ line v) L) k ≤ rate z * value z (layer V L) k := by
  cases k with
  | zero =>
    simp only [value,layer,pow_zero,one_mul]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (rate_ge hz h)
  | succ k =>
    apply move h
    have ht := split_le hz (a := layer V L) (b := layer (V ⊔ line v) L)
      (c := layer (V ⊔ line v) L) (by simp [layer]) (new_line V L v) k
    exact ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (inc hz _ _) hz))

theorem bound_list (L : Space X) (S : Finset (X → ℝ)) (hz : 0 ≤ z) (h : z < 1) (k : ℕ) :
    value z (layer (Submodule.span ℝ (S : Set (X → ℝ))) L) k ≤
      rate z ^ (S.card+1)*dim L := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [coe_empty,Submodule.span_empty,card_empty,zero_add,pow_one]
    exact begin_bound L hz h k
  | @insert v S hv ih =>
    rw [coe_insert,Submodule.span_insert,sup_comm,card_insert_of_notMem hv,
      pow_succ' _ (S.card+1),mul_assoc]
    exact (next_line _ _ v hz h k).trans (mul_le_mul_of_nonneg_left ih (rate_pos h).le)

theorem linear (V L : Space X) (hz : 0 ≤ z) (h : z < 1) (k : ℕ) :
    value z (layer V L) k ≤ rate z ^ (dim V+1)*dim L := by
  classical
  let Z := V.subtype ∘ finBasis ℝ V
  let S := univ.image Z
  have hs : (S : Set (X → ℝ)) = Set.range Z := by simp [S]
  have he : S.card ≤ dim V := card_image_le.trans (by rw [card_univ,Fintype.card_fin]; rfl)
  have hh := bound_list L S hz h k
  rw [hs,show Submodule.span ℝ (Set.range Z) = V from basis_span V] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (rate_ge hz h) (Nat.add_le_add_right he 1)) (Nat.cast_nonneg _))

end LogRank.Weighted
