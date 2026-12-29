module

public import LogRank.SwapDualLocal
public import LogRank.SwapDualSwitch

/-! A large class of equal rows gives price two, with no restriction on the other rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

open BlockMoment
variable [Fintype X] [Fintype Y] [Nonempty Y] {f : X → Y → Bool}

theorem from_class (hr : (commMatrix f).rank ≤ r) (hh : height r < h)
    {U : Finset X} (hu : Fintype.card X ≤ 2^h * U.card)
    (he : ∀ i ∈ U, ∀ x ∈ U, ∀ y, f i y = f x y) : Good f h 2 h := by
  obtain ⟨I,_,a,B,_,hc⟩ := coordinates f hr
  have hl := hc.toLabels
  have hj : Fintype.card (Unit ⊕ I) ≤ 2^h := by
    rw [Fintype.card_sum,Fintype.card_unit]
    refine le_trans (b := 2^(height r+1)) ?_ (Nat.pow_le_pow_right (by decide) hh)
    rw [pow_succ]
    have hp := hc.card
    have : 0 < 2^(height r) := by positivity
    omega
  have ha : Labels f a B h :=
    { hl with card := hl.card.trans (Nat.pow_le_pow_right (by decide) hh.le) }
  refine good_iff.mpr ⟨I,inferInstance,Unit ⊕ I,inferInstance,a,B,tag a U,
    ha,unit_tag hl.unit _,hj,hu.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro x hx
  have hs (i : X) (hi : i ∈ U) : a i = a x := by
    have eq (y : Y) : a i ⬝ᵥ B y = a x ⬝ᵥ B y := by
      rw [dotProduct_comm (a i),dotProduct_comm (a x),hl.sign,hl.sign]
      simp only [Paths.signed,of_apply,he i hi x hx y]
    ext j
    have hv : a i ⬝ᵥ Pi.single j (1:ℝ) = a x ⬝ᵥ Pi.single j (1:ℝ) := by
      rw [← hc.iso,← hc.iso (a x)]
      simp_rw [eq]
    simpa using hv
  refine mem_filter.mpr ⟨mem_univ _,gate (a x),gate_read hl.unit hx hs,?_⟩
  simpa using gate_cost (hl.unit x)

end LogRank.SwapDual
