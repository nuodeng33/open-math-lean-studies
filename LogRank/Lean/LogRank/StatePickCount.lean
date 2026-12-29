module

public import LogRank.StatePickTrial
public import LogRank.EvasivePath

/-! A dense set of marked positions in each row survives deletion of exceptional columns. Afterwards select the answer on those positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Abundant
variable {a p j : ℕ} {f : X → Y → Bool} {z : Matrix X Z ℝ} {S T U : Finset X}

variable {P : X → Finset Y}

omit [Fintype X] in
theorem many [Nonempty Y] (ht : T.Nonempty) (B : Finset Y)
    (hb : 2*2^q*B.card ≤ Fintype.card Y)
    (hp : ∀ x ∈ T, Fintype.card Y ≤ 2^q*(P x).card) :
    ∃ y ∉ B, T.card ≤ 2^(q+1)*(T.filter (fun x => y ∈ P x)).card := by
  let L : X → Finset Y := fun x => P x \ B
  have hh (x : X) (hx : x ∈ T) : Fintype.card Y ≤ 2^(q+1)*(L x).card := by
    have he : (P x).card ≤ (L x).card + B.card := card_le_card_sdiff_add_card
    have h := (hp x hx).trans (Nat.mul_le_mul_left _ he)
    rw [mul_add] at h
    rw [pow_succ']
    rw [mul_assoc] at hb ⊢
    omega
  have hs : T.card*Fintype.card Y ≤
      2^(q+1)*∑ y : Y, (T.filter (fun x => y ∈ L x)).card := by
    have h := sum_le_sum hh
    rw [sum_const,smul_eq_mul,← mul_sum] at h
    convert h using 2
    simp only [card_filter]
    rw [sum_comm]
    simp
  by_contra! hn
  have hm : 2^(q+1)*∑ y : Y, (T.filter (fun x => y ∈ L x)).card < T.card*Fintype.card Y := by
    rw [mul_sum,mul_comm T.card,← card_univ,← smul_eq_mul,← sum_const]
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro y _
    by_cases h : y ∈ B
    · simpa [L,h] using ht.card_pos
    have hh : T.filter (fun x => y ∈ L x) ⊆ T.filter (fun x => y ∈ P x) := by
      intro x hx
      exact mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_sdiff.mp (mem_filter.mp hx).2).1⟩
    exact (Nat.mul_le_mul_left _ (card_le_card hh)).trans_lt (hn y h)
  exact hm.not_ge hs

omit [Fintype X] [Fintype Y] in
theorem bit {y : Y} (he : T.card ≤ 2^(q+1)*(T.filter (fun x => y ∈ P x)).card)
    (f : X → Y → Bool) :
    ∃ b S, S ⊆ T ∧ T.card ≤ 2^(q+2)*S.card ∧ ∀ x ∈ S, y ∈ P x ∧ f x y = b := by
  obtain ⟨b,h⟩ := Evasive.majority (T.filter fun x => y ∈ P x) (fun x => f x y)
  refine ⟨b,_,(filter_subset _ _).trans (filter_subset _ _),
    ?_,fun x hx => ⟨(mem_filter.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩⟩
  rw [pow_succ _ (q+1),mul_assoc]
  exact he.trans (Nat.mul_le_mul_left _ h)

end LogRank.StatePick
