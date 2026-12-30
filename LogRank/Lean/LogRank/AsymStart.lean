module

public import LogRank.AsymRoom

/-! Start with the full set of columns at every anchor. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Real
open scoped Classical
open LogRankConjecture
variable {X Y Z : Type} {a b c d j k m n p q r s t u v B C : ℕ} {f : X → Y → Bool}

open Matrix Jet Rounds Compression Grade Blend
set_option exponentiation.threshold 10000

variable [Fintype X] [Fintype Y] [Nonempty Y]

/-- The input rank only determines the total number of reductions. -/
theorem start (h : Capacity n k v b) (hr : (commMatrix f).rank+1 ≤ b^n) :
    ∃ (d : ℕ) (z : X → Fin d → ℝ),
      State f z (fun _ => 1) (fun _ => univ) b v 0 (n+10) k k (n+1) := by
  obtain ⟨d,l,w,hd,hl,hw,ht⟩ := (initial_price f).short
  have hb := h.two
  have hk := h.pos
  have hs := (Paths.signed_rank f).trans hr
  refine ⟨d,l,hk,fun _ => ⟨le_rfl,hk⟩,width_start _ hb
    (by rw [Fintype.card_fin,hd];exact hs),fun _ => univ_nonempty,?_,?_⟩
  · intro x
    rw [allowance,pow_zero,mul_one]
    exact (hl x).trans (one_le_pow₀ (b_one hb))
  intro x y _
  apply fits_start
  apply Represents.extend (k := 1) hk
  refine ⟨place (letter (Fin d)) (w y),place_out _ _ (no_letter (Fin d)),?_,?_⟩
  · rw [en_place]
    have ha : ((commMatrix f).rank:ℝ)+1 ≤ (b:ℝ)^n := by exact_mod_cast hr
    exact (hw y).trans (pow_le_pow_left₀ (by positivity)
      (ha.trans (pow_le_pow_right₀ (b_one hb) (by omega))) _)
  intro i
  rw [read_letters,sub_dotProduct,ht,ht]

end LogRank.Asym
