module

public import LogRank.FrostNumbers
public import LogRank.FrostWitnessBase
public import LogRank.FrostMixed

/-! Each term in the multilinear expansion is bounded in one of two ways.
With many exceptional positions, use the contraction. With few, use the detector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d p t a e r : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
variable {P : Matrix (Words H L d a) (Words H L d a) ℝ}
variable {x y v : H → ℝ} {w : L → ℝ} {b : ℕ}

theorem subset_bound (hQ : Contractive Q) (hp : Smooth Q d t a P)
    (hd : 16 ≤ d) (ht : 1 ≤ (t:ℝ)) (hw : en w = 1)
    (hx : en x ≤ 1) (hy : en y ≤ 1/(t:ℝ)^4)
    (hq : en (Q *ᵥ pair x w) ≤ 1/(t:ℝ)^(2*d+12))
    (T : Finset (Fin (length d*(d*a)))) :
    en (P *ᵥ mixed x y w T) ≤ 2^((d+1)*a+1) * (1/(t:ℝ)^(4*a)) := by
  unfold Smooth at hp
  rcases le_total a T.card with hj|hj
  · exact (hp.short _).trans ((mix_mass hx hy hw T).trans (hot_cost hj ht _))
  apply le_of_mul_le_mul_left _ hp.pos
  have hh := hp.output (mixed x y w T)
  rw [transpose_transpose,detector] at hh
  have he (k : ℕ) : 1/(t:ℝ)^k ≤ 1 := div_le_self zero_le_one (one_le_pow₀ ht)
  have h := mix_test hQ hx (hy.trans (he _)) hw hq (he _) (active d a) (d*a) T
  rw [active_card hd] at h
  exact hh.trans (h.trans (cold_cost hd hj ht _))

theorem split_bound (hQ : Contractive Q) (hp : Smooth Q d t a P)
    (h : Room d e b) (ht : t = b^(8*d)) (ha : 0 < a)
    (hw : en w = 1) (hs : Split Q d t v w) :
    en (P *ᵥ Match.pure v w (length d*(d*a))) ≤ 1/(b:ℝ)^(27*(d*a)) := by
  obtain ⟨x,y,rfl,hx,hy,hq⟩ := hs
  have ht₁ : 1 ≤ (t:ℝ) := by exact_mod_cast h.pos.trans_le ((power_ge h).trans_eq ht.symm)
  have hh := Match.mass_sum_le univ
    (fun T : Finset (Fin (length d*(d*a))) => P *ᵥ mixed x y w T)
    (fun T _ => subset_bound hQ hp h.order ht₁ hw hx hy hq T)
  rw [card_univ,Fintype.card_finset,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat] at hh
  rw [mix_sum,mulVec_sum]
  simp only [← Finset.sum_apply] at hh
  exact hh.trans (mix_charge h ht ha)

end LogRank.Frost
