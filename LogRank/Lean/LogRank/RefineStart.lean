module

public import LogRank.RefineTrack

/-! Normalize a square-root price factorization at the beginning of the sequence. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Refine

open Finset Real
open scoped Classical
open Matrix LogRankConjecture Jet Moment Rounds Compression Grade Blend
variable {X Y Z V I : Type} {a b c d j k m n p q r s t u v B C G K : ℕ} {f : X → Y → Bool}
set_option exponentiation.threshold 70000

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem start (h : Parameters k s B) (hf : (commMatrix f).rank ≤ r)
    (hr : r+1 ≤ B^(2878*k)) (hp : Price (Paths.signed f) (2*√((r:ℝ)+1))) :
    ∃ (d : ℕ) (z : X → Fin d → ℝ),
      Track f z (fun _ => 1) (fun _ => univ) B s 0 (45*k+10) k k (170*k+1) := by
  obtain ⟨d,l,w,hd,hl,hw,ht⟩ := hp.short
  have hb : 2 ≤ B^17 := h.lo.trans (Nat.le_self_pow (by decide) _)
  have hk := h.pos
  have hs := (Paths.signed_rank f).trans ((Nat.add_le_add_right hf 1).trans (h.budget hr))
  refine ⟨d,l,hk,fun _ => ⟨le_rfl,hk⟩,width_start _ hb
    (by rw [Fintype.card_fin,hd];exact hs),fun _ => univ_nonempty,?_,?_⟩
  · intro x
    rw [radius,pow_zero,mul_one]
    exact (hl x).trans (one_le_pow₀ (b_one h.lo))
  intro x y _
  apply fits_start
  apply Represents.extend (k := 1) hk
  refine ⟨place (letter (Fin d)) (w y),place_out _ _ (no_letter (Fin d)),?_,?_⟩
  · rw [en_place]
    have hx : 2 ≤ B^32 := h.lo.trans (Nat.le_self_pow (by decide) _)
    exact (hw y).trans (pow_le_pow_left₀ (by positivity)
      ((h.power_bound hr).trans (pow_le_pow_right₀ (b_one hx) (by omega))) _)
  intro i
  rw [read_letters,sub_dotProduct,ht,ht]

end LogRank.Refine
