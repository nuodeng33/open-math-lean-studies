module

public import RankCompetition.TR05.GroupMinors

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped Classical
open Finset

namespace RankCompetition.TR05.Fan.Tags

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

theorem separate (I : Type) [Fintype I] [Nonempty I] (m : ℕ)
    (h : Fintype.card I ^ 3 * 3 ^ m < 4 ^ m) :
    ∃ f : I → Fin m → Bool, ∀ x y z : I, x ≠ y → x ≠ z →
      ∃ i, f x i ≠ f y i ∧ f x i ≠ f z i := by
  let T := {p : I × I × I // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2}
  let bad (p : T) := univ.filter fun a : I → Bool => ¬ good p.val.1 p.val.2.1 p.val.2.2 a
  let fail (p : T) : Finset (Fin m → I → Bool) := Fintype.piFinset fun _ => bad p
  let N := Fintype.card (I → Bool)
  have count : Fintype.card T ≤ Fintype.card I ^ 3 := by
    apply (Fintype.card_subtype_le _).trans
    rw [Fintype.card_prod, Fintype.card_prod]
    exact le_of_eq (by ring)
  have bound (p : T) : 4 ^ m * (fail p).card ≤ 3 ^ m * N ^ m := by
    simp only [fail, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]
    rw [← mul_pow, ← mul_pow]
    exact Nat.pow_le_pow_left (one _ _ _ p.property.1 p.property.2) m
  have small : (univ.biUnion fail).card < (univ : Finset (Fin m → I → Bool)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4 ^ m))
    calc
      _ ≤ 4 ^ m * ∑ p, (fail p).card := Nat.mul_le_mul_left _ card_biUnion_le
      _ ≤ Fintype.card T * (3 ^ m * N ^ m) := by
        rw [mul_sum]
        simpa using sum_le_card_nsmul univ (fun p => 4 ^ m * (fail p).card)
          (3 ^ m * N ^ m) (fun p _ => bound p)
      _ ≤ Fintype.card I ^ 3 * (3 ^ m * N ^ m) := Nat.mul_le_mul_right _ count
      _ < 4 ^ m * N ^ m := by
        rw [← mul_assoc]
        exact Nat.mul_lt_mul_of_pos_right h (pow_pos Fintype.card_pos _)
  obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨fun x i => a i x, fun x y z hy hz => ?_⟩
  by_contra hn
  apply ha
  refine mem_biUnion.mpr ⟨⟨(x, y, z), hy, hz⟩, mem_univ _, ?_⟩
  exact Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨mem_univ _, fun hi => hn ⟨i, hi⟩⟩

end RankCompetition.TR05.Fan.Tags
