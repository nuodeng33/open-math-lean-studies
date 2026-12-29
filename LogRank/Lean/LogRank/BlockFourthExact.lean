module

public import LogRank.BlockFourthMono

/-! The two-way criterion concerns a further rectangle. Requiring the whole table to pass is substantially stronger. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockFourth

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment PairLaw
variable {s t l α β ρ γ : ℝ}


def Uniform : Prop :=
  ∃ K p : ℕ, 0 < K ∧ 0 < p ∧
    ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      Local f r (K*height r^p) (K*height r^p)

theorem of_claim (h : Claim) : Uniform := by
  obtain ⟨A,p,hp⟩ := claim_iff_polyCost.mp h
  refine ⟨A+1,p+1,by omega,by omega,fun r X Y _ _ f hr => ?_⟩
  apply local_of_short (hp _ _ f) _ (by have := height_pos r; positivity)
  apply lt_of_le_of_lt (Nat.mul_le_mul_left A
    ((Nat.pow_le_pow_left (height_mono hr) p).trans
      (Nat.pow_le_pow_right (height_pos r) (Nat.le_succ _))))
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by have := height_pos r; positivity)

theorem claim_of (h : Uniform) : Claim := by
  obtain ⟨K,p,hK,_,he⟩ := h
  apply claim_iff_polyCost.mpr
  refine ⟨65000002*K,5+p,fun X Y _ _ f => ?_⟩
  let r := (commMatrix f).rank
  have hh := height_pos r
  have hk : 0 < K*height r^p := by positivity
  have ht := cost (b := K*height r^p) (f := f) le_rfl hk
    (fun l e => he r _ _ _ (rank_pullInputs f l e))
  apply (computes_iff _).mpr
  refine ht.trans ?_
  change _ ≤ _ * height r ^ (5+p)
  rw [pow_add]
  have hv : height r ≤ height r^5 := by
    simpa only [pow_one] using Nat.pow_le_pow_right hh (by decide : 1 ≤ 5)
  have h₀ := Nat.mul_le_mul_right (K*height r^p)
    (show height r+1 ≤ 2*height r^5 by omega)
  linarith only [h₀]

theorem claim_iff : Claim ↔ Uniform := ⟨of_claim,claim_of⟩

end LogRank.BlockFourth
