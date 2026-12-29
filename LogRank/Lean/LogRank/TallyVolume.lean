module

public import LogRank.TallyTrace

/-! Recover a lower bound for the number of distinct usable letters after exposure. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


variable [Fintype Z] [Nonempty Z] {V : Words Z m} {T : Finset (Fin m)} {a : ℕ}

/-- Only the unexposed coordinates are used to measure the surviving alphabet. -/
theorem volume (u : Trace univ V ∅ T b a) (hm : a < m)
    (hb : b ≤ c * (m-a)) (A : Finset Z) (ha : ∀ x ∈ V, ∀ i, x i ∈ A) :
    Fintype.card Z ≤ 2^c * A.card := by
  let P := univ \ T
  let g (s : V) (i : P) : A := ⟨s.val i.val,ha _ s.property _⟩
  have hg : Function.Injective g := by
    intro s t hh
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact u.fixed i hi s s.property t t.property
    exact congrArg Subtype.val (congrFun hh ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩)
  have ht := Fintype.card_le_of_injective g hg
  rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe,
    show P.card = m-T.card by simp [P,card_sdiff_of_subset]] at ht
  have hc := u.charge
  simp only [mass,card_univ,Fintype.card_fun,Fintype.card_fin,card_empty,pow_zero,
    mul_one] at hc
  have hq := u.size
  rw [card_empty,zero_add] at hq
  have hl : T.card < m := hq.trans_lt hm
  have hr : Fintype.card Z ^ (m-T.card) ≤ 2^b * V.card := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos (Fintype.card_pos (α := Z)) T.card)
    rw [Nat.pow_sub_mul_pow _ hl.le,mul_assoc]
    exact hc
  have hp : 2^b ≤ (2^c)^(m-T.card) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (hb.trans (Nat.mul_le_mul_left _ (by omega)))
  have hs := hr.trans (Nat.mul_le_mul hp ht)
  rw [← mul_pow] at hs
  exact le_of_not_gt (fun h => hs.not_gt (Nat.pow_lt_pow_left h (by omega)))

end LogRank.Tally
