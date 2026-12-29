module

public import LogRank.SwapDualShort

/-! An exact formulation with one orientation, fixed price and arbitrary finite matrix tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

/-- There is a universal exponent and coefficient. All row labels are
retained in the test, and the squared operator price is fixed at two. -/
def Uniform : Prop :=
  ∃ K p : ℕ, 0 < K ∧ 0 < p ∧
    ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      OneSide f (K*height r^p) 2 (K*height r^p)

theorem large {K p r : ℕ} (hK : 0 < K) (hp : 0 < p) :
    height r ≤ K*height r^p := by
  have hx : height r ≤ height r^p := by
    simpa only [pow_one] using Nat.pow_le_pow_right (height_pos r) hp
  exact hx.trans (Nat.le_mul_of_pos_left _ hK)

theorem of_claim (h : Claim) : Uniform := by
  obtain ⟨A,p,hp⟩ := claim_iff_polyCost.mp h
  refine ⟨A+2,p+1,by omega,by omega,fun r X Y _ _ f hr => ?_⟩
  apply short hr _ (hp _ _ f)
  · apply lt_of_le_of_lt (Nat.mul_le_mul_left A
      ((Nat.pow_le_pow_left (height_mono hr) p).trans
        (Nat.pow_le_pow_right (height_pos r) (Nat.le_succ _))))
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by have := height_pos r; positivity)
  apply lt_of_le_of_lt (large (K := A+1) (p := p+1) (by omega) (by omega))
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by have := height_pos r; positivity)

theorem claim_of (h : Uniform) : Claim := by
  obtain ⟨K,p,hK,hp,he⟩ := h
  apply claim_iff_polyCost.mpr
  refine ⟨130000002*K^5,p*5,fun X Y _ _ f => ?_⟩
  let r := (commMatrix f).rank
  let h := K*height r^p
  have hh : height r ≤ h := large hK hp
  have h₀ := (height_pos _).trans_le hh
  have ht := cost (b := h) (f := f) hh le_rfl (by decide : 0 < 2)
    (fun l e => he r _ _ _ (rank_pullInputs f l e))
  apply (computes_iff _).mpr
  refine ht.trans ?_
  change _ ≤ _ * height r ^ (p*5)
  rw [pow_mul,mul_assoc 130000002,← mul_pow]
  change _ ≤ 130000002 * h^5
  have hx : h^2 ≤ h^5 := Nat.pow_le_pow_right h₀ (by decide)
  have hy : (height r+1)*h ≤ 2*h^2 := by
    exact (Nat.mul_le_mul_right h (by omega : height r+1 ≤ 2*h)).trans_eq (by ring)
  linarith only [hx,hy]

theorem claim_iff : Claim ↔ Uniform := ⟨of_claim,claim_of⟩

end LogRank.SwapDual
