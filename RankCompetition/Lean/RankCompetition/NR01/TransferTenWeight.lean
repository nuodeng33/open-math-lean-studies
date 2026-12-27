module

public import RankCompetition.NR01.TransferTenRidge

/-! Count four-label incidences on both sides of the cut.
A boundary occurrence has multiplicity one. Every other
occurrence has multiplicity two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Ten.CapGeometry
open RankCompetition.NR01.Odd.Slice

variable {W : Submodule ℝ V10} {b : V10} {a : Fin 10}

namespace Deletion
variable (R : Deletion W b a)

lemma hit_balance {S : Finset (Fin 9)} (hs : S ∈ lower R.below 4) :
    (hits R.below S).card + (if S ∈ rim R.below then 1 else 0) = 2 := by
  obtain ⟨hc,hp⟩ := lower_pos.mp hs
  have hi := card_le_card (hits_mono R.below_sub S)
  have he := ridge_two R.gen R.ray R.dim hc (hp.trans_le hi)
  split
  next h => rw [(mem_rim.mp h).2]
  next h =>
    rw [mem_rim] at h
    omega

lemma rim_balance :
    5 * R.below.card + (rim R.below).card = 2 * (lower R.below 4).card := by
  have hstep (X) (hx : X ∈ R.below) :
      ∑ S ∈ lower R.below 4, (if S ⊆ X then 1 else 0 : ℕ) = 5 := by
    have he : (lower R.below 4).filter (· ⊆ X) = X.powersetCard 4 := by
      ext S
      rw [mem_filter,mem_lower,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.1⟩,fun h => ⟨⟨h.2,X,hx,h.1⟩,h.1⟩⟩
    rw [← card_filter,he,card_powersetCard,R.complete_below X hx]
    decide
  have hhit : ∑ S ∈ lower R.below 4, (hits R.below S).card = 5 * R.below.card := by
    simp only [hits,card_filter]
    rw [sum_comm,sum_congr rfl hstep,sum_const,smul_eq_mul,mul_comm]
  have hrim : (lower R.below 4).filter (· ∈ rim R.below) = rim R.below := by
    ext S
    rw [mem_filter]
    exact and_iff_right_of_imp fun h => (mem_filter.mp h).1
  have ht : ∑ S ∈ lower R.below 4,
      ((hits R.below S).card + if S ∈ rim R.below then 1 else 0) =
      ∑ _S ∈ lower R.below 4, 2 := sum_congr rfl fun _ h => R.hit_balance h
  rw [sum_add_distrib,hhit,← card_filter,hrim,sum_const,smul_eq_mul,mul_comm _ 2] at ht
  exact ht

end Deletion

end RankCompetition.NR01.Odd.Ten.CapGeometry
