module

public import LogRank.LiftPoint

/-! Extract the full old cube by alternating over vertices in the lifted alphabet. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Jet Compression

variable {I : Type} {b D : ℕ} {τ a C ε : ℝ}

private theorem unpack_eval (z : I → ℝ) (l : List (Key I b)) :
    (l.map (liftPoint b z)).prod =
      if ∀ u ∈ l, u.val.length ≠ 0 then ((l.flatMap Subtype.val).map z).prod else 0 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    simp only [List.forall_mem_cons]
    by_cases h : u.val.length = 0
    · simp [liftPoint, List.length_eq_zero_iff.mp h]
    simp only [liftPoint, ↓reduceIte, h, ne_eq, not_false_eq_true, true_and,
      Jet.eval, List.flatMap_cons, List.map_append, List.prod_append, mul_ite, mul_zero]

variable [DecidableEq I]

private theorem old_value (τ : ℝ) (x : Finset I) (l : List I) :
    (l.map (nodes I τ x)).prod = if l.toFinset ⊆ x then τ ^ l.length else 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.prod_cons, ih, List.toFinset_cons, insert_subset_iff,
      List.length_cons, pow_succ']
    by_cases hi : i ∈ x
    · simp [nodes_of_mem hi, hi, mul_ite]
    simp [nodes_of_notMem hi, hi]

variable [Fintype I]

private theorem subset_weight (S : Finset I) :
    (∑ y : Finset I, if y ⊆ S then (-1 : ℝ) ^ y.card else 0) =
      if S = ∅ then 1 else 0 := by
  rw [← sum_filter, show univ.filter (fun y => y ⊆ S) = S.powerset by ext; simp]
  have he : (∑ y ∈ S.powerset, (-1 : ℝ) ^ y.card) = ∏ _i ∈ S, (1 + (-1 : ℝ)) := by
    rw [prod_one_add]
    simp
  rw [he]
  by_cases h : S = ∅
  · simp [h]
  simp [prod_const, zero_pow (mt card_eq_zero.mp h), h]

private theorem select_old (τ : ℝ) (l : List I) :
    (∑ y : Finset I, (-1 : ℝ) ^ y.card * (l.map (nodes I τ yᶜ)).prod) =
      if l.toFinset = univ then τ ^ l.length else 0 := by
  calc
    _ = ∑ y : Finset I, (if y ⊆ l.toFinsetᶜ then (-1 : ℝ) ^ y.card else 0) *
        τ ^ l.length := by
      refine sum_congr rfl fun y _ => ?_
      rw [old_value]
      simp only [subset_compl_comm (s := l.toFinset) (t := y), mul_ite, ite_mul, mul_zero, zero_mul]
    _ = _ := by
      rw [← sum_mul, subset_weight]
      simp only [Finset.compl_eq_empty_iff, ite_mul, one_mul, zero_mul]

private def liftDetector (τ : ℝ) (w : Key (Key I b) D) : ℝ :=
  ∑ y : Finset I, (-1 : ℝ) ^ y.card * Jet.eval (liftPoint b (nodes I τ yᶜ)) w

private theorem lift_extract (g : Key (Key I b) D → ℝ)
    (hg : ∀ x : Finset I, Jet.eval (liftPoint b (nodes I τ x)) ⬝ᵥ g =
      a * ∏ i : I, nodes I τ x i) :
    liftDetector τ ⬝ᵥ g = a * τ ^ Fintype.card I := by
  symm
  calc
    _ = ∑ y : Finset I, (-1 : ℝ) ^ y.card *
        (Jet.eval (liftPoint b (nodes I τ yᶜ)) ⬝ᵥ g) := by
      symm
      rw [sum_eq_single_of_mem (∅ : Finset I) (mem_univ _) (fun y _ hy => ?_)]
      · rw [hg]
        simp
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hy
      have he : (∏ j : I, nodes I τ yᶜ j) = 0 :=
        prod_eq_zero (mem_univ i) (nodes_of_notMem (by simpa using hi))
      rw [hg, he, mul_zero, mul_zero]
    _ = _ := by
      simp only [dotProduct, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      simp only [← mul_assoc, ← sum_mul, liftDetector]

private theorem lift_energy (ht : 0 < τ) (ht' : τ ≤ 1) :
    en (liftDetector τ : Key (Key I b) D → ℝ) ≤
      (Fintype.card (Key (Key I b) D) : ℝ) * (τ ^ Fintype.card I) ^ 2 := by
  rw [en_sum]
  calc
    _ ≤ ∑ _w : Key (Key I b) D, (τ ^ Fintype.card I) ^ 2 := by
      refine sum_le_sum fun w _ => ?_
      simp only [liftDetector, Jet.eval, unpack_eval]
      by_cases hv : ∀ u ∈ w.val, u.val.length ≠ 0
      · simp only [ite_eq_left hv, select_old]
        split
        · rename_i h
          have hw := List.toFinset_card_le (w.val.flatMap Subtype.val)
          rw [h, card_univ] at hw
          exact pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one ht.le ht' hw) 2
        simp only [zero_pow (by decide : 2 ≠ 0)]
        exact sq_nonneg _
      simp only [ite_eq_right hv, mul_zero, sum_const_zero, zero_pow (by decide : 2 ≠ 0)]
      exact sq_nonneg _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

theorem lift_cube_lower (ht : 0 < τ) (ht' : τ ≤ 1) (g : Key (Key I b) D → ℝ)
    (hg : ∀ x : Finset I, Jet.eval (liftPoint b (nodes I τ x)) ⬝ᵥ g =
      a * ∏ i : I, nodes I τ x i) :
    a ^ 2 ≤ (Fintype.card (Key (Key I b) D) : ℝ) * en g := by
  have he := (Angle.cs (liftDetector τ) g).trans
    (mul_le_mul_of_nonneg_right (lift_energy ht ht') (en_nn g))
  rw [lift_extract g hg, mul_pow] at he
  apply le_of_mul_le_mul_left _ (show 0 < (τ ^ Fintype.card I) ^ 2 by positivity)
  unfold en
  linarith only [he]

theorem lift_expensive (ht : 0 < τ) (ht' : τ ≤ 1)
    (h : C * (Fintype.card (Key (Key I b) D) : ℝ) ^ 2 * ε < a ^ 4)
    (g : Key (Key I b) D → ℝ)
    (hg : ∀ x : Finset I, Jet.eval (liftPoint b (nodes I τ x)) ⬝ᵥ g =
      a * ∏ i : I, nodes I τ x i) :
    C * ε < en g ^ 2 := by
  have h₂ := pow_le_pow_left₀ (sq_nonneg a) (lift_cube_lower ht ht' g hg) 2
  rw [← pow_mul, mul_pow] at h₂
  rw [mul_comm C, mul_assoc] at h
  by_contra! hh
  exact h.not_ge (h₂.trans (mul_le_mul_of_nonneg_left hh (by positivity)))

end LogRank.NilTest
