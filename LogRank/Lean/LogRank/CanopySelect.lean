module

public import LogRank.CanopySpread

/-! A rank bound alone gives a large subtable whose two unit-ball lists obey the same tail law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


open LogRankConjecture
variable {f : X → Y → Bool} {x : X → H → ℝ} {y : Y → H → ℝ}

def NearUnit (L : ℝ) (U : Finset X) (x : X → H → ℝ) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → δ ≤ 1/4 →
    ((U.filter fun i => en (x i) ≤ 1-δ).card:ℝ) ≤ (U.card:ℝ) * exp (2 - L*(δ/16))

structure Selection (L : ℝ) (f : X → Y → Bool) (U : Finset X) (T : Finset Y)
    (c : ℝ) (x : X → H → ℝ) (y : Y → H → ℝ) : Prop extends Fit f U T c x y where
  stable : Stable f L c U T
  rows : Dispersed L c U x
  cols : Dispersed L c T y
  full : NearUnit L U x
  dual : NearUnit L T y

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {r : ℕ}

theorem select (hl : 0 < L) (hr : (commMatrix f).rank ≤ r) :
    ∃ (U : Finset X) (T : Finset Y) (d : ℕ) (c : ℝ) (x : X → Fin d → ℝ)
      (y : Y → Fin d → ℝ), Selection L f U T c x y ∧ d ≤ r+1 ∧
      (√((r:ℝ)+1))⁻¹ ≤ c ∧ loss U T ≤ L * log ((r:ℝ)+1) / 2 := by
  obtain ⟨U,T,d,c,u,v,h,hd,hs,hc,hm⟩ := ranked hl hr
  exact ⟨U,T,d,c,u,v,⟨h,hs,hs.spread h hl.le,Stable.spread hs.swap h.swap hl.le,
    fun {_} => hs.surface h hl.le,fun {_} => Stable.surface hs.swap h.swap hl.le⟩,hd,hc,hm⟩

end LogRank.Canopy
