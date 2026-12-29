module

public import LogRank.JointPickMax

/-! Charge both sides of restriction and the change of the disagreement fraction in one comparison. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointPick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real
variable {t L s ε θ : ℝ}

variable {f : X → Y → Bool} {w : Bool} {S U : Finset X} {T V : Finset Y} {p : ℝ}
open Moment

variable [Fintype I] [Fintype J] {z : Matrix X I ℝ} {v : Matrix Y J ℝ}

open StatePick (merit view avg_bounded avg_rank log_scale from_log)

def UnitRows (z : Matrix X I ℝ) : Prop := ∀ i, z i ⬝ᵥ z i ≤ 1

structure Bounded (z : Matrix X I ℝ) (h : ℕ) : Prop where
  len : UnitRows z
  dim : z.rank ≤ 2^h

theorem Bounded.loss (h : Bounded z k) (ht : 0 ≤ t) (hs : S.Nonempty)
    (hu : U.Nonempty) :
    log ((U.card:ℝ)/S.card) ≤ merit z t U - merit z t S + t*(1+(k:ℝ)) := by
  have he := (view z U).lower (avg_bounded h.len _) ((avg_rank z U).trans h.dim)
  have hv := (view z S).nonpos (avg_bounded h.len _)
  unfold merit
  rw [log_div (card_real hu).ne' (card_real hs).ne']
  linarith only [mul_le_mul_of_nonneg_left he ht,mul_nonpos_of_nonneg_of_nonpos ht hv]

theorem compare (hz : Bounded z k) (hv : Bounded v k) (ht : 0 ≤ t)
    (hs : S.Nonempty) (hr : T.Nonempty) (hu : U.Nonempty) (hw : V.Nonempty)
    (hc : score f z v t L s w U V ≤ score f z v t L s w S T) :
    log ((U.card:ℝ)/S.card) + log ((V.card:ℝ)/T.card) ≤
      2*t*(1+k) + L*(log (rate f w U V+s)-log (rate f w S T+s)) := by
  unfold score at hc
  linarith only [hc,hz.loss ht hs hu,hv.loss ht hr hw]

theorem Best.tracks (h : Best f z v t L s w S T) (hz : UnitRows z)
    (ht : 0 < t) (he : 0 ≤ ε) (hs : 0 < s) (hL : 0 ≤ L) (hT : T.Nonempty)
    (hb : 4*(1+(n:ℝ)) ≤ t*ε^2) : Tracks z S n ε := by
  apply Tilts.tracks (a := L/(rate f w S T+s)) (g := deg f w T) _ hz ht he hb
  apply tangent _ (deg_nn _ _ _) hs hL
  intro U hu hn
  have hc := h w U hu T Subset.rfl hn hT
  unfold score rate at hc
  linarith only [hc]

end LogRank.JointPick
