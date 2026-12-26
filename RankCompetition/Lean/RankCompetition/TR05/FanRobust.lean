module

public import RankCompetition.TR05.GroupMinors

/-!
A weighted product counts separating words that continue to work
after removing any six coordinates. The one-column estimate is the
same forcing injection as for ordinary separating words.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset

namespace RankCompetition.TR05.Fan.Robust

private def good {I : Type} (x y z : I) (a : I → Bool) : Prop :=
  a x ≠ a y ∧ a x ≠ a z

-- Force both other sites to oppose x, retaining their old bits for recovery.
private theorem one {I : Type} [Fintype I] (x y z : I) (hy : x ≠ y) (hz : x ≠ z) :
    4 * (univ.filter fun a : I → Bool => ¬ good x y z a).card ≤
      3 * Fintype.card (I → Bool) := by
  let force (a : I → Bool) (i : I) := if i = y ∨ i = z then !(a x) else a i
  have ok (a : I → Bool) : good x y z (force a) := by
    simp [good, force, hy, hz]
  let encode (a : I → Bool) : {b // good x y z b} × Bool × Bool :=
    (⟨force a, ok a⟩, a y, a z)
  have inj : Function.Injective encode := by
    intro a b e
    have eq : force a = force b := congrArg (fun p => p.1.val) e
    funext i
    by_cases hi : i = y ∨ i = z
    · rcases hi with rfl | rfl
      · exact congrArg (fun p => p.2.1) e
      · exact congrArg (fun p => p.2.2) e
    simpa [force, hi] using congrFun eq i
  have h := Fintype.card_le_of_injective encode inj
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_bool] at h
  rw [← Fintype.card_subtype, Fintype.card_subtype_compl]
  omega

private def weight {I : Type} (x y z : I) (a : I → Bool) : ℕ :=
  4 + if ¬ good x y z a then 60 else 0

private theorem cost {I : Type} [Fintype I] (x y z : I) (hy : x ≠ y) (hz : x ≠ z) :
    ∑ a, weight x y z a ≤ 49 * Fintype.card (I → Bool) := by
  unfold weight
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, card_univ,
    smul_eq_mul, smul_eq_mul]
  have := one x y z hy hz
  omega

private theorem loss {I : Type} {m : ℕ} (x y z : I) (a : Fin m → I → Bool)
    (F : Finset (Fin m)) (hf : F.card ≤ 6) (hn : ∀ i ∉ F, ¬ good x y z (a i)) :
    64 ^ m ≤ 16 ^ 6 * ∏ i, weight x y z (a i) := by
  calc
    64 ^ m = ∏ _ : Fin m, (64 : ℕ) := by simp
    _ ≤ ∏ i, (if i ∈ F then 16 else 1) * weight x y z (a i) := by
      apply prod_le_prod
      intro i _
      by_cases hi : i ∈ F
      · simp only [hi, ↓reduceIte, weight]
        split <;> decide
      · simp [hi, weight, hn i hi]
    _ ≤ _ := by
      rw [prod_mul_distrib, ← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hf)

theorem separate (I : Type) [Fintype I] [Nonempty I] (m : ℕ)
    (h : Fintype.card I ^ 3 * 16^6 * 49^m < 64^m) :
    ∃ f : I → Fin m → Bool, ∀ x y z : I, x ≠ y → x ≠ z →
      ∀ F : Finset (Fin m), F.card ≤ 6 → ∃ i ∉ F, f x i ≠ f y i ∧ f x i ≠ f z i := by
  let T := {p : I × I × I // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2}
  let N := Fintype.card (I → Bool)
  let W (p : T) (a : Fin m → I → Bool) :=
    16 ^ 6 * ∏ i, weight p.val.1 p.val.2.1 p.val.2.2 (a i)
  have count : Fintype.card T ≤ Fintype.card I ^ 3 := by
    apply (Fintype.card_subtype_le _).trans
    rw [Fintype.card_prod, Fintype.card_prod]
    exact le_of_eq (by ring)
  have bound (p : T) : ∑ a, W p a ≤ 16 ^ 6 * (49 * N) ^ m := by
    let w := weight p.val.1 p.val.2.1 p.val.2.2
    unfold W
    rw [← mul_sum, ← Fintype.prod_sum (fun _ : Fin m => w), prod_const,
      card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cost _ _ _ p.property.1 p.property.2) m)
  have small : ∃ a, ∑ p, W p a < 64 ^ m := by
    by_contra! hn
    apply (Nat.mul_lt_mul_of_pos_right h (pow_pos (show 0 < N from Fintype.card_pos) m)).not_ge
    calc
      64 ^ m * N ^ m = ∑ _ : Fin m → I → Bool, (64 : ℕ) ^ m := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, smul_eq_mul, mul_comm]
      _ ≤ ∑ a, ∑ p, W p a := sum_le_sum fun a _ => hn a
      _ = ∑ p, ∑ a, W p a := sum_comm
      _ ≤ ∑ _ : T, 16 ^ 6 * (49 * N) ^ m := sum_le_sum fun p _ => bound p
      _ ≤ Fintype.card I ^ 3 * (16 ^ 6 * (49 * N) ^ m) := by
        rw [sum_const, card_univ, smul_eq_mul]
        exact Nat.mul_le_mul_right _ count
      _ = _ := by rw [mul_pow]; ring
  obtain ⟨a, ha⟩ := small
  refine ⟨fun x i => a i x, fun x y z hy hz F hf => ?_⟩
  by_contra hn
  let p : T := ⟨(x, y, z), hy, hz⟩
  have hl : 64 ^ m ≤ W p a := loss x y z a F hf fun i hi he => hn ⟨i, hi, he⟩
  exact ha.not_ge (hl.trans (single_le_sum (f := fun q => W q a)
    (fun _ _ => Nat.zero_le _) (mem_univ p)))

end RankCompetition.TR05.Fan.Robust
