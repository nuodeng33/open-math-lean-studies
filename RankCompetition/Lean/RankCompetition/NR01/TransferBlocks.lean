module

public import RankCompetition.NR01.TransferCodes

/-! Projecting the masks to blocks of labels gives bounds even when the
blocks overlap. Disjoint blocks with a local capacity estimate yield a
particularly simple product bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer

variable {I V : Type*} [DecidableEq I] {A : V → Finset I}

def restriction (C : Finset (Finset I)) (B : Finset I) :=
  C.image fun s => s ∩ B

lemma restrict_union (C : Finset (Finset I)) (B D : Finset I) :
    (restriction C (B ∪ D)).card ≤ (restriction C B).card * (restriction C D).card := by
  let f := fun p : Finset I × Finset I => p.1 ∪ p.2
  have h : restriction C (B ∪ D) ⊆ ((restriction C B) ×ˢ (restriction C D)).image f := by
    intro s hs
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hs
    refine mem_image.mpr ⟨(u ∩ B,u ∩ D),
      mem_product.mpr ⟨mem_image_of_mem _ hu,mem_image_of_mem _ hu⟩,?_⟩
    exact (inter_union_distrib_left _ _ _).symm
  exact (card_le_card h).trans (card_image_le.trans (card_product _ _).le)

lemma restrict_family (C : Finset (Finset I)) (S : Finset (Finset I)) :
    (restriction C (S.biUnion id)).card ≤ ∏ B ∈ S, (restriction C B).card := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [biUnion_empty,prod_empty]
    apply Finset.card_le_one.mpr
    intro s hs u hu
    obtain ⟨v,_,rfl⟩ := mem_image.mp hs
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    simp
  | insert B S h ih =>
    rw [biUnion_insert, prod_insert h]
    exact (restrict_union C B _).trans (Nat.mul_le_mul_left _ ih)

variable [Fintype I] [Fintype V]

theorem Reversible.block_bound (h : Reversible A) (t : Finset I)
    (S : Finset (Finset I)) (hs : S.biUnion id = univ) {d : ℕ}
    (hd : ∀ x, (A x ∩ t).card = d) :
    Fintype.card V ^ 2 * 2^d ≤ ∏ B ∈ S, (restriction (codes A t) B).card ^ 2 := by
  have he := restrict_family (codes A t) S
  rw [hs, show restriction (codes A t) univ = codes A t by simp [restriction]] at he
  rw [prod_pow]
  exact (h.uniform t hd).trans (Nat.pow_le_pow_left he 2)

def Partition (S : Finset (Finset I)) :=
  S.biUnion id = univ ∧ (↑S : Set (Finset I)).PairwiseDisjoint id

omit [Fintype I] [Fintype V] in
lemma partition_sum_aux (S : Finset (Finset I)) (hd : (↑S : Set (Finset I)).PairwiseDisjoint id)
    (u : Finset I) : (u ∩ S.biUnion id).card = ∑ B ∈ S, (u ∩ B).card := by
  have h : u ∩ S.biUnion id = S.biUnion fun B => u ∩ B := by
    ext i
    simp [mem_biUnion]
    grind
  rw [h,card_biUnion]
  intro a ha b hb hn
  exact (hd ha hb hn).mono inter_subset_right inter_subset_right

lemma Partition.sum (S : Finset (Finset I)) (hs : Partition S) (u : Finset I) :
    ∑ B ∈ S, (u ∩ B).card = u.card := by
  rw [← partition_sum_aux S hs.2 u,hs.1,inter_univ]

lemma Partition.total (S : Finset (Finset I)) (hs : Partition S) :
    ∑ B ∈ S, B.card = Fintype.card I := by
  simpa using Partition.sum S hs univ

/-- Each block gets a budget of one bit per label and one per erased
coordinate. A possible parity allowance is tracked as a scalar inequality. -/
theorem Reversible.capacity (h : Reversible A) (t : Finset I)
    {S : Finset (Finset I)} (hs : Partition S) (d : Finset I → ℕ)
    (hd : ∀ B ∈ S, ∀ x, (A x ∩ t ∩ B).card = d B)
    {a b : ℕ} (hb : a * (∏ B ∈ S, (restriction (codes A t) B).card ^ 2) ≤
      b * ∏ B ∈ S, 2^(B.card + d B)) :
    a * Fintype.card V ^ 2 ≤ b * 2^(Fintype.card I) := by
  have he (x) : (A x ∩ t).card = ∑ B ∈ S, d B := by
    rw [← Partition.sum S hs]
    exact sum_congr rfl fun B hB => hd B hB x
  have hp := Nat.mul_le_mul_left a (h.block_bound t S hs.1 he)
  rw [Finset.prod_pow_eq_pow_sum, sum_add_distrib, Partition.total _ hs, pow_add] at hb
  rw [← mul_assoc] at hp hb
  exact Nat.le_of_mul_le_mul_right (hp.trans hb) (by positivity)

end RankCompetition.NR01.Transfer
