module

public import LogRank.FlipsSwap

/-! A short list hits every block family of mass at least three
quarters when the traces on that same list length have small growth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Flips

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z I : Type} {a b d h k m n r s t : ℕ}


variable [Fintype Z] [Nonempty Z] [Fintype I]

private theorem rooms {N L : ℕ} (hn : 0 < N) (hl : 3*N ≤ 4*L) (hm : m < 2^n) :
    N^(2*n)*m < L^(2*n)*2^(2*n) := by
  have hh : N^2*2 ≤ (L*2)^2 := by
    have h := Nat.pow_le_pow_left hl 2
    nlinarith
  rw [pow_mul,← mul_pow L, pow_mul]
  exact (Nat.mul_lt_mul_of_pos_left hm (by positivity : 0 < (N^2)^n)).trans_le
    (by rw [← mul_pow]; exact Nat.pow_le_pow_left hh _)

theorem sample (B : I → Finset Z)
    (h : ∀ p : Row Z (2*n), (tags B p).card ≤ m) (hm : m < 2^n) :
    ∃ z : Row Z (2*n), ∀ i, 3*Fintype.card Z ≤ 4*(B i).card → ∃ j, z j ∈ B i := by
  by_contra! hno
  choose u hu ho using hno
  have he (p : Row Z (2*n)) : Nonempty (↥(tags B p) ↪ Fin m) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h p)
  let e := fun p => Classical.choice (he p)
  have hh := Fintype.card_le_of_injective _ (inject (B:=B) u ho e)
  have ht : Fintype.card (Row Z (2*n) × Row Z (2*n) × Fin m) <
      Fintype.card (Tickets B u) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_sigma]
    rw [← smul_eq_mul,← card_univ,← sum_const]
    apply sum_lt_sum_of_nonempty univ_nonempty
    intro p _
    simp only [card_univ,Row,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
      Fintype.card_coe]
    exact rooms Fintype.card_pos (hu p) hm
  exact ht.not_ge hh

end LogRank.Flips
