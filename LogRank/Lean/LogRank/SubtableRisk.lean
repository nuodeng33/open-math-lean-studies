module

public import LogRank.SubtableFibers

/-! A rule covering a dense family of samples cannot always output a small set unless it inspects many input positions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Nonempty X]
    {p : Reader X m} {U : Finset (Fin m → X)} {S : Finset (Fin m)}

theorem needed (h : ∀ s ∈ U, risky p s) (hd : Reads p d)
    (hm : Fintype.card (Fin m → X) ≤ 2^b*U.card) : m ≤ d+16*b := by
  obtain ⟨S,hs,hp⟩ := hd
  obtain ⟨V,hv,hc,he⟩ := restrict_pos S U
  have h₀ := hm.trans (Nat.mul_le_mul_left _ hc)
  have h₁ := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le h₀)
  have h₂ : V.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left h₁)
  have hh := fixed (p := p) (fun i hi => h i (hv hi)) h₂ he hp
  let N := Fintype.card X
  have hn : 0 < N := Fintype.card_pos
  have hs' : S.card ≤ m := by simpa using card_le_univ S
  rw [Fintype.card_fun,Fintype.card_fin] at h₀
  have h₃ : N^(m-S.card) ≤ 2^b*V.card := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hn S.card)
    rw [← pow_add,add_tsub_cancel_of_le hs',mul_left_comm]
    exact h₀
  have h₄ : (16:ℕ)^(m-S.card) ≤ (16-1)^(m-S.card)*2^b := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos hn (m-S.card))
    apply (Nat.mul_le_mul_left _ h₃).trans
    rw [mul_left_comm]
    apply (Nat.mul_le_mul_left _ hh).trans_eq
    rw [mul_pow]
    change 2^b*(15^(m-S.card)*N^(m-S.card)) = 15^(m-S.card)*2^b*N^(m-S.card)
    ring
  have hk := max_loss (by decide : 1 < (16:ℕ)) (by norm_num) h₄
  omega

end LogRank.Subtable
