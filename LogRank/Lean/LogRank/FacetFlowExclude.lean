module

public import LogRank.FacetFlowInner
public import LogRank.PaneFlow
public import LogRank.PrismLift

/-! A pointwise choice of a second direction cannot maintain a large response on many labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {K e : ℕ} {x : Y → H → ℝ} {y : Y → L → ℝ}
    {z : Y → Z → ℝ} {Q F : Matrix Z (H × L) ℝ}

open HalveFlow PaneFlow

variable {d g : ℕ}

theorem impossible [Nonempty H] [Nonempty L] (hK : 10^10 ≤ K)
    (hb : Pulse.Budget d e g K) (hr : Ready K e U x y z Q s) : False := by
  refine outer hK hr ?_
  intro V hv hn hl F hf hs
  have job : Job K s x y z V F :=
    ⟨hK,hf,hr.lo,fun i hi => hr.zunit i (hv hi),hs,HalveFlow.choose hK⟩
  exact job.inner hb hr hv hn hl

theorem exclude (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (U : Finset Y) : PrismLift.Excluded K e U := by
  intro H L Z _ _ _ v F h
  obtain ⟨I,J,_,_,_,_,V,x,y,z,Q,s,_,hr⟩ := PaneFlow.prepare hK he h
  exact impossible (le_trans (by decide) hK) hb hr

theorem directional {v : Y → H → ℝ}
    (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hu : U.Nonempty) (hH : Fintype.card H ≤ K^e) (hL : Fintype.card L ≤ K^e)
    (hZ : Fintype.card Z ≤ K^e) (hq : Contractive Q) (hv : ∀ i ∈ U, v i ⬝ᵥ v i ≤ 1)
    (h : ∀ w : L → ℝ, w ⬝ᵥ w = 1 →
      (∑ i ∈ U, if 4/(K:ℝ)^4000 < test Q (tens (v i) w) then (1:ℝ) else 0)
        ≤ (U.card:ℝ) * exp (-(K:ℝ)^200000)) :
    (∑ i ∈ U, if Bad K Q (v i) then (1:ℝ) else 0) < (U.card:ℝ) * exp (-(K:ℝ)^6000) := by
  by_contra! hh
  exact exclude hK he hb U (v := v) (Q := Q) ⟨hu,hH,hL,hZ,hq,hv,h,hh⟩

end LogRank.FacetFlow
