module

public import LogRank.SubtableRisk

/-! A single exceptional family of words controls all possible choices of protocol, including choices made after seeing both samples. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X]

def bad (D : Finset (Reader X m)) : Finset (Fin m → X) :=
  univ.filter fun s => ∃ p ∈ D, risky p s

theorem rare [Nonempty X] (D : Finset (Reader X m)) (hc : D.card ≤ 2^b)
    (hd : ∀ p ∈ D, Reads p d) (hk : d+16*(k+b) < m) :
    2^k*(bad D).card < Fintype.card (Fin m → X) := by
  by_contra! hs
  have hp (w : bad D) : ∃ p : D, risky p.val w.val := by
    obtain ⟨p,hq,h⟩ := (mem_filter.mp w.property).2
    exact ⟨⟨p,hq⟩,h⟩
  have h₀ : (bad D).Nonempty :=
    card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hs))
  obtain ⟨w,hw⟩ := h₀
  choose a ha using hp
  let : Nonempty ↥D := ⟨a ⟨w,hw⟩⟩
  obtain ⟨p,hp'⟩ := Periods.largest a
  let U := univ.filter fun s => risky p.val s
  have hq : (univ.filter fun t => a t=p).card ≤ U.card := by
    apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
    intro t ht
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2 ▸ ha t⟩
  rw [Fintype.card_coe,Fintype.card_coe] at hp'
  have h : Fintype.card (Fin m → X) ≤ 2^(k+b)*U.card := by
    rw [pow_add,mul_assoc]
    exact hs.trans (Nat.mul_le_mul_left _ (hp'.trans (Nat.mul_le_mul hc hq)))
  exact hk.not_ge (needed (fun _ hu => (mem_filter.mp hu).2) (hd _ p.property) h)

theorem outside [Nonempty X] {B : Finset (Fin m → X)}
    (hb : 2^k*B.card < Fintype.card (Fin m → X)) : ∃ s, s ∉ B := by
  by_contra! h
  have ht : B = univ := eq_univ_of_forall h
  rw [ht,card_univ] at hb
  exact hb.not_ge (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

end LogRank.Subtable
