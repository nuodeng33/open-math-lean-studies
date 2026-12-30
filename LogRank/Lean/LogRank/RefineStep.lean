module

public import LogRank.RefinePass
public import LogRank.RefineTrack
public import LogRank.RefineFit

/-! One norm reduction with different bases for testing and exact interpolation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 70000

variable [Fintype Z] [Fintype X] {w : Z → ℕ}
    {z : X → Z → ℝ} {T : X → Finset Y} {g : X → Y → Bool}

theorem step (h : Parameters k s B) (hkK : k ≤ K) (hr : (Paths.signed g).rank ≤ (B^17)^(170*k))
    (hd : 2*K+2*K+1 ≤ B) (ha : 10 ≤ a) (hs : Track g z w T B s j a K G C) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Counts (B^17) (2*k) T U ∧
      Track g z' u U B s (j+1) (a-1) (4*K) (8*k*G) (C+stepCost (170*k)*(2*k)) := by
  have h₂ : 2 ≤ B^32 := h.lo.trans (Nat.le_self_pow (by decide) _)
  obtain ⟨hg,hw,hz,hT,hrow,hrep⟩ := hs
  choose F hh hn using fun x => Grade.normalize h₂ x (hrep x)
  have hk := h.pos
  have hγ : 1 ≤ 2*(k:ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*k)
  have hp : Pass w (2*G) z T (smallTests F g (B^32) a) (2*(k:ℝ)) (1+(2*(k:ℝ))⁻¹)
      (B^17) (170*k) (2*k) C := by
    refine passes_ready h.support hr (by omega) hγ rfl _ (hw.mono (by omega)) hz
      (test_rank hh) hT ?_ ?_
    · intro x y
      exact testColumn_mass (hn x y).1.energy
        ((correction_small g h₂ ha x y).trans (p_small h₂))
    intro x y
    exact quadratic (hn x y).2 (hn x y).1
  obtain ⟨V,inst,u,z',e,U,hU,hu,hW,he,hclean⟩ := hp
  have hm : 2*G ≤ 8*k*G := Nat.mul_le_mul_right G (by omega)
  refine ⟨V,inst,u,lift s z',U,hU,by omega,hu.mono hm,
    (hW.smul ((s:ℝ)^262)).smul ((s:ℝ)^132),hU.pos,lift_bound h hrow he,?_⟩
  intro x y hy
  exact refit (F := F) h hkK hd ha (hn x y).1 e hu hg (hn x y).2 hclean hy ((hU x).1 hy)

end LogRank.Refine
