module

public import LogRank.RibbonRadius

/-! Start every anchor with every column of the clipped table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend Refine
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 18000

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem start (h : Parameters k s B) (hf : (commMatrix f).rank ≤ r)
    (hr : r+1 ≤ B^(191*k)) (hp : Price (Paths.signed f) (2*√((r:ℝ)+1))) :
    ∃ (d : ℕ) (z : X → Fin d → ℝ),
      FitsAt f z (fun _ => 1) (fun _ => univ) B s 0 (3*k+10) k k (12*k+1) := by
  obtain ⟨d,l,w,hd,hl,hw,ht⟩ := hp.short
  have hb : 2 ≤ B^17 := h.lo.trans (Nat.le_self_pow (by decide) _)
  have hk := h.pos
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans (support h hr))
  refine ⟨d,l,hk,fun _ => ⟨le_rfl,hk⟩,width_start _ hb
    (by rw [Fintype.card_fin,hd];exact hs),fun _ => univ_nonempty,?_,?_⟩
  · intro x
    rw [energy,pow_zero,mul_one]
    exact (hl x).trans (one_le_pow₀ (b_one h.lo))
  intro x y _
  apply fits_start
  apply Represents.extend (k := 1) hk
  refine ⟨place (letter (Fin d)) (w y),place_out _ _ (no_letter (Fin d)),?_,?_⟩
  · rw [en_place]
    have hx : 2 ≤ B^32 := h.lo.trans (Nat.le_self_pow (by decide) _)
    exact (hw y).trans (pow_le_pow_left₀ (by positivity)
      ((initial h hr).trans (pow_le_pow_right₀ (b_one hx) (by omega))) _)
  intro i
  rw [read_letters,sub_dotProduct,ht,ht]

end LogRank.Ribbon
