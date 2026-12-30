module

public import LogRank.RibbonRadius

/-! One application of the reduced probe budget followed by graded recovery. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 18000

variable [Fintype Z] [Fintype X] {w : Z → ℕ}
    {z : X → Z → ℝ} {T : X → Finset Y} {g : X → Y → Bool}

set_option maxHeartbeats 600000 in
theorem step (h : Parameters k s B) (h4 : 4 ≤ k) (hkK : k ≤ K) (hr : (Paths.signed g).rank ≤ (B^17)^(12*k))
    (hd : 2*K+2*K+1 ≤ B) (ha : 10 ≤ a) (hs : FitsAt g z w T B s j a K G C) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Ribbon.Counts (B^17) (2*k) T U ∧
      FitsAt g z' u U B s (j+1) (a-1) (4*K) (8*k*G) (C+stepCost (12*k)*(2*k)) := by
  have h₂ : 2 ≤ B^32 := h.lo.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨hg,hw,hz,hT,hrow,hrep⟩ := hs
  choose F hh hn using fun x => Grade.normalize h₂ x (hrep x)
  have hk := h.pos
  have hγ : 1 ≤ 2*(k:ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*k)
  have hp : Ribbon.Pass w (2*G) z T (smallTests F g (B^32) a) (2*(k:ℝ)) (1+(2*(k:ℝ))⁻¹)
      (B^17) (12*k) (2*k) C := by
    have hb : 32 ≤ B^17 := h.small.trans (Nat.le_self_pow (by decide) _)
    have hl : 2*(12*k)+2 ≤ B^17 := (show 2*(12*k)+2 ≤ s by have := h.scale; omega).trans
      (h.param.trans (Nat.le_self_pow (by decide) _))
    refine passes_of_power (e := 2*k) hb hl (by omega) (reserve h h4) hr (by omega) hγ rfl _ (hw.mono (by omega)) hz
      (test_rank hh) hT ?_ ?_
    · intro x y
      exact testColumn_mass (hn x y).1.energy
        ((correction_small g h₂ ha x y).trans (p_small h₂))
    intro x y
    exact quadratic (hn x y).2 (hn x y).1
  obtain ⟨V,inst,u,z',e,U,hU,hu,hW,he,hclean⟩ := hp
  have hm : 2*G ≤ 8*k*G := Nat.mul_le_mul_right G (by omega)
  refine ⟨V,inst,u,lift s z',U,hU,by omega,hu.mono hm,
    (hW.smul ((s:ℝ)^262)).smul ((s:ℝ)^132),hU.pos,lift_price h hrow he,?_⟩
  intro x y hy
  exact Refine.refit (F := F) h hkK hd ha (hn x y).1 e hu hg (hn x y).2 hclean hy ((hU x).1 hy)

end LogRank.Ribbon
