module

public import LogRank.CanopyDense

/-! Two different uniform responses on one set for each side of a binary table. -/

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
variable {k n d e g p q m : ℕ}

variable {r a b : ℕ}

def DenseTested (K e q : ℕ) (R : ℝ) (U : Finset X) (x : X → H → ℝ) : Prop :=
  ∀ {m p : ℕ}, m ≤ K → q+p+2400 ≤ e →
    ∀ {J Z : Type} [Fintype J] [Fintype Z] (Q : Matrix Z (Deck H J m) ℝ), Contractive Q →
      Angle.mass Q ≤ (K:ℝ)^p →
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ (U.card:ℝ) * exp (-(K:ℝ)^5999) ∧
      DenseSafe K R x V Q

structure Bounds (K n e q : ℕ) (R : ℝ) (U : Finset X) (x : X → H → ℝ) : Prop where
  thin : ThinCloud K R U x
  many : Tested K n e q U x
  dense : DenseTested K e q R U x

theorem both_rates (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hc : 0 < c) (hn : 1 ≤ n) (hs : productScale K n * c^2 ≤ 1)
    (hH : Fintype.card H ≤ K^q) (hu : U.Nonempty) (hx : ∀ i ∈ U, en (x i) ≤ 1)
    (h : Dispersed (stake K) c U x) : Bounds K n e q (radius K c) U x := by
  have hk := hb.real
  have hthin := cloud hb.large hc hu hx h
  refine ⟨hthin,from_dispersion hK he hb hc hn hs hH hu hx h,?_⟩
  intro l p hl hd J Z _ _ Q hq hm
  have hR := (room (by linarith : 1 ≤ (K:ℝ)) hc hs).1
  obtain ⟨V,hv,hsize,hv'⟩ := dense_products hK he hb hd hH hR hthin hq hm
  exact ⟨V,hv,hsize.trans (cost_small hk hl U),hv'⟩

end LogRank.Canopy
