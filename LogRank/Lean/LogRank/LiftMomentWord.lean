module

public import LogRank.LiftCube

/-! An alternating moment on unrestricted lists, including concatenations beyond the cap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest.LiftMoment

open Finset Jet

variable {I Z : Type} {b D : ℕ} {τ ξ : ℝ}

private theorem scaled_word (ξ : ℝ) (z : I → ℝ) (l : List (Key I b)) :
    (l.map (ξ • liftPoint b z)).prod =
      if ∀ u ∈ l, u.val.length ≠ 0 then
        ξ ^ l.length * ((l.flatMap Subtype.val).map z).prod else 0 := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons, List.prod_cons, ih, Pi.smul_apply, smul_eq_mul]
    simp only [List.forall_mem_cons]
    by_cases h : u.val.length = 0
    · simp [liftPoint, List.length_eq_zero_iff.mp h]
    simp only [liftPoint, ↓reduceIte, h, ne_eq, not_false_eq_true, true_and,
      Jet.eval, List.flatMap_cons, List.map_append, List.prod_append, mul_ite, mul_zero,
      List.length_cons, pow_succ]
    split <;> ring

variable [DecidableEq I]

private theorem vertex_word (τ : ℝ) (x : Finset I) (l : List I) :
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

def alt (x : Finset I → Z → ℝ) (l : List Z) : ℝ :=
  ∑ y : Finset I, (-1 : ℝ) ^ y.card * (l.map (x yᶜ)).prod

private theorem cancel_subset (S : Finset I) :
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

theorem alt_nil [Nonempty I] (x : Finset I → Z → ℝ) : alt x [] = 0 := by
  simpa [alt] using cancel_subset (univ : Finset I)

private theorem vertices_alt (τ : ℝ) (l : List I) :
    alt (nodes I τ) l = if l.toFinset = univ then τ ^ l.length else 0 := by
  calc
    _ = ∑ y : Finset I, (if y ⊆ l.toFinsetᶜ then (-1 : ℝ) ^ y.card else 0) *
        τ ^ l.length := by
      refine sum_congr rfl fun y _ => ?_
      rw [vertex_word]
      simp only [subset_compl_comm (s := l.toFinset) (t := y), mul_ite, ite_mul, mul_zero, zero_mul]
    _ = _ := by
      rw [← sum_mul, cancel_subset]
      simp only [Finset.compl_eq_empty_iff, ite_mul, one_mul, zero_mul]

theorem alt_bound (hξ : 0 < ξ) (ht : 0 < τ) (ht' : τ ≤ 1) (l : List (Key I b)) :
    |alt (fun U : Finset I => ξ • liftPoint b (nodes I τ U)) l| ≤
      ξ ^ l.length * τ ^ Fintype.card I := by
  by_cases hv : ∀ u ∈ l, u.val.length ≠ 0
  · have he : alt (fun U : Finset I => ξ • liftPoint b (nodes I τ U)) l =
        ξ ^ l.length * alt (nodes I τ) (l.flatMap Subtype.val) := by
      rw [alt, alt, mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [scaled_word, ite_eq_left hv, mul_left_comm]
    rw [he, abs_mul, abs_of_pos (pow_pos hξ _), vertices_alt]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    split
    · rename_i h
      have hw := List.toFinset_card_le (l.flatMap Subtype.val)
      rw [h, card_univ] at hw
      rw [abs_of_pos (pow_pos ht _)]
      exact pow_le_pow_of_le_one ht.le ht' hw
    rw [abs_zero]
    positivity
  simp only [alt, scaled_word, ite_eq_right hv, mul_zero, sum_const_zero, abs_zero]
  positivity

def sample (x : Finset I → Z → ℝ) (q : ℝ) (w : Key Z D) : ℝ := alt x w.val / q

theorem sample_central (x : Finset I → Z → ℝ) (q : ℝ) :
    Square.central (sample (D := D) x q) := by
  intro a b h
  unfold sample alt
  congr 1
  exact sum_congr rfl fun y _ => congrArg _ ((h.map (x yᶜ)).prod_eq)

theorem sample_pair (x : Finset I → Z → ℝ) [Fintype Z] (q : ℝ)
    {a : ℝ} (p : Key Z D → ℝ)
    (hp : ∀ U : Finset I, Jet.eval (x U) ⬝ᵥ p = a * ∏ i : I, nodes I τ U i) :
    p ⬝ᵥ sample x q = a * τ ^ Fintype.card I / q := by
  rw [dotProduct_comm, dotProduct]
  simp only [sample, div_mul_eq_mul_div, ← sum_div]
  congr 1
  calc
    _ = ∑ y : Finset I, (-1 : ℝ) ^ y.card * (Jet.eval (x yᶜ) ⬝ᵥ p) := by
      symm
      simp only [dotProduct, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun w _ => ?_
      simp only [← mul_assoc, ← sum_mul, alt, Jet.eval]
    _ = _ := by
      rw [sum_eq_single_of_mem (∅ : Finset I) (mem_univ _) (fun y _ hy => ?_)]
      · rw [hp]
        simp
      obtain ⟨i, hi⟩ := ne_empty_iff_nonempty.mp hy
      have he : (∏ j : I, nodes I τ yᶜ j) = 0 :=
        prod_eq_zero (mem_univ i) (nodes_of_notMem (by simpa using hi))
      rw [hp, he, mul_zero, mul_zero]

end LogRank.NilTest.LiftMoment
