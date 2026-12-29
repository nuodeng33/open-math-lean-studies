module

public import LogRank.SlotMenuClosed

/-! The adaptive error vanishes exactly by retaining one group of letters per member. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SlotMenu

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real PairBlock StructureCompetition SlotMove
variable {D T : Type} {s t ε Γ : ℝ} {j : ℕ}

open SlotDual SlotMix SlotLetters

theorem letter_bits (n : ℕ) : Fintype.card (alphabet n) = 2^(12*n+2) := by
  unfold SlotDual.alphabet Letter
  rw [Fintype.card_prod,SlotBases.card_T,SlotBases.card_D,← pow_add]
  congr 1
  omega

theorem upper (hs : slots n ≤ j*h) (hd : h*(12*n+2) ≤ k) (ht : 1 ≤ t) :
    cost n k t j = 0 := by
  have hh : Fintype.card (alphabet n)^h ≤ 2^k := by
    rw [letter_bits,← pow_mul,mul_comm]
    exact Nat.pow_le_pow_right (by decide) hd
  obtain ⟨C,hc,hj,he⟩ := cover (Paths.signed (H (4*n))) (fun x y => Angle.sign_square _ x y)
    (slots_pos n) hs hh ht
  have h₁ := W_le_menuErr (attainable t) (compact n) (inhabited n) C hc hj
  have h₂ : 1 ≤ j := (Finset.card_pos.mpr hc).trans_le hj
  refine le_antisymm (h₁.trans ?_) ?_
  · apply (menuErr_le_iff _ (inhabited n) _ _ _ (compact n)).mpr
    rintro _ ⟨⟨p,q⟩,rfl⟩
    obtain ⟨a,ha,hF⟩ := he p q
    exact (Finset.inf'_le (f := fun z => strategyErr (attainable t) z
      (query (Paths.signed (H (4*n))) p q)) ha).trans (contained hF)
  exact (W_inf_nonneg _ (compact n) (inhabited n)).trans
    (W_inf_le_W _ (compact n) (inhabited n) (available (by linarith : 0 ≤ t)) h₂)

theorem adaptive (hd : 12*n+2 ≤ k) (ht : 1 ≤ t) :
    W_inf (fun a : Members n k => attainable t a) (target n) = 0 := by
  apply le_antisymm _ (W_inf_nonneg _ (compact n) (inhabited n))
  have h₀ : 0 ≤ t := by linarith
  apply (W_inf_le_W _ (compact n) (inhabited n) (available h₀) (slots_pos n)).trans
  exact (upper (h := 1) (by simp) (by simpa using hd) ht).le

end LogRank.SlotMenu
