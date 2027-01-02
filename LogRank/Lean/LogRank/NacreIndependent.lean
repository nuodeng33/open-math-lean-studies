module

public import LogRank.NacreMixed
public import LogRank.NacreBase

/-! The strengthened tail estimate covers all powers used in the descent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nacre

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression MatchScale
variable {d q e t a b h k u : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {V : Finset Y}
    {P : Matrix (Frost.Words H L d a) (Frost.Words H L d a) ℝ}

theorem independent (C : Frost.Witness Q d t V) (hC : Lumen.Fast C q)
    (hQ : Contractive Q) (hs : Scale d q e t)
    (hR : Room d k b) (hb : b = t^(q*u)) (hh : h = 8*d*u)
    (hl : 256*h ≤ length d) (hu : q*u ≤ t)
    (hp : Quartz.Smooth Q d t h a P) (ha₀ : 0 < a) (ha : a ≤ t^(2*(d+q))) :
    (∑ i : V, ∑ j : V, en (P *ᵥ
      pair (mono (C.v i) (length d*(d*a))) (mono (C.w j) (length d*(d*a))))) ≤
       (Fintype.card V:ℝ)^2 * Frost.slack (d*a) * (1/(b:ℝ)^(22*(d*a))) := by
  have hd : 0 < d := by have := hR.order; omega
  have h₀ := hR.pos
  have ht : 1 ≤ (t:ℝ) := by exact_mod_cast hs.room.pos
  let K := 1/(b:ℝ)^(27*(d*a))
  have hx (i j : V) : en (P *ᵥ
        pair (mono (C.v i) (length d*(d*a))) (mono (C.w j) (length d*(d*a)))) ≤
      K + (if ¬ Lumen.Split Q d t q (C.v i) (C.w j) then (1:ℝ) else 0) := by
    split
    · unfold Quartz.Smooth at hp
      refine (hp.short _).trans ?_
      change en (pair _ _) ≤ _
      rw [en_pair,en_mono,en_mono,show en (C.v i) = 1 from C.left i,
          show en (C.w j) = 1 from C.right j,one_pow,one_mul]
      exact le_add_of_nonneg_left (by unfold K; positivity)
    rename_i hj
    rw [add_zero,← pure_eq]
    exact split_bound hQ hp hR hb hh hl hs.upper ht ha₀ (C.right j) (not_not.mp hj)
  apply le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hx i j)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Fintype.card_coe]
  unfold Lumen.Fast at hC
  have he := hC.trans (mul_le_mul_of_nonneg_right (rare_charge hs.more hb hu ha) (sq_nonneg _))
  apply le_trans (add_le_add le_rfl he)
  apply le_trans _ (show (V.card:ℝ)^2 * (K+K) ≤ _ from by
    rw [mul_assoc ((V.card:ℝ)^2) (Frost.slack (d*a))]
    exact mul_le_mul_of_nonneg_left (Frost.average_charge hR (by positivity : 0 < d*a))
      (sq_nonneg _))
  unfold K
  exact le_of_eq (by ring)

end LogRank.Nacre
