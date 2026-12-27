module

public import LogRank.MultiplierLine

/-! A finite-dimensional bound for the generating function. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BinaryGrowth

open ProductGrowth Paired Module Finset
variable {X : Type} [Fintype X]

omit [Fintype X] in
theorem base_weight (L : Space X) (k : ℕ) :
    weight (layer ⊥ L) k + dim L ≤ 2^(k+1)*dim L := by
  induction k with
  | zero => simp [weight,layer,two_mul]
  | succ k ih =>
    rw [weight,show layer ⊥ L (k+1) = dim L by simp [layer],
      pow_succ _ (k+1),Nat.mul_right_comm]
    omega

theorem finite_bound (L : Space X) (S : Finset (X → ℝ)) (k : ℕ) :
    weight (layer (Submodule.span ℝ (S : Set (X → ℝ))) L) k ≤
      2^(k+1+S.card)*dim L := by
  classical
  induction S using Finset.induction_on generalizing k with
  | empty =>
    rw [coe_empty,Submodule.span_empty,card_empty,add_zero]
    exact le_trans (Nat.le_add_right _ _) (base_weight L k)
  | @insert v S hv ih =>
    rw [coe_insert,Submodule.span_insert,sup_comm,card_insert_of_notMem hv]
    let V := Submodule.span ℝ (S : Set (X → ℝ))
    change weight (layer (V ⊔ line v) L) k ≤ _
    induction k with
    | zero =>
      have hm := ih 0
      rw [weight,show layer (V ⊔ line v) L 0 = dim L by simp [layer]]
      simp only [weight,layer,pow_zero,one_mul] at hm
      exact hm.trans (Nat.mul_le_mul_right _
        (Nat.pow_le_pow_right (by decide) (by omega)))
    | succ k hk =>
      refine (line_weight V L v k).trans ((Nat.add_le_add (ih (k+1)) hk).trans_eq ?_)
      rw [show k+1+(S.card+1)=k+1+1+S.card by omega,
        show k+1+1+(S.card+1)=k+1+1+S.card+1 by omega,
        pow_succ _ (k+1+1+S.card)]
      ring

theorem upper (V L : Space X) (k : ℕ) :
    weight (layer V L) k ≤ 2^(k+1+dim V)*dim L := by
  classical
  let z := V.subtype ∘ finBasis ℝ V
  let S := univ.image z
  have hs : (S : Set (X → ℝ)) = Set.range z := by simp [S]
  have he : S.card ≤ dim V := card_image_le.trans (by rw [card_univ,Fintype.card_fin]; rfl)
  have hh := finite_bound L S k
  rw [hs,show Submodule.span ℝ (Set.range z) = V from basis_span V] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))

theorem point_bound {V P L : Space X} (hv : Binary V) (h₁ : 1 ≤ V)
    (he : ∀ i : ℕ, V^i ≤ (1 ⊔ P)^i * L) :
    Fintype.card X ≤ (2^(1+dim P)*dim L)^2 := by
  let k := Fintype.card X
  have h := lower k hv h₁ (Nat.le_succ _)
  have hm : weight (series V) k ≤ weight (layer P L) k :=
    monotone (fun j => ProductGrowth.mono (he j)) k
  have hu := h.trans (Nat.pow_le_pow_left (hm.trans (upper P L k)) 2)
  rw [add_assoc k, pow_add 2 k, mul_assoc,mul_pow,← pow_mul,mul_comm k (2:ℕ),
    pow_mul,show (2:ℕ)^2 = 4 by decide] at hu
  exact Nat.le_of_mul_le_mul_left hu (by positivity)

end LogRank.BinaryGrowth
