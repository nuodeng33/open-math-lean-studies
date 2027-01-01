module

public import LogRank.CanopyTune

/-! The two sides of a single selected rectangle support arbitrary subsequent tensor tests. -/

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

def Tested (K n e q : ℕ) (U : Finset X) (x : X → H → ℝ) : Prop :=
  ∀ {m p : ℕ}, q+p+2400*m ≤ e →
    ∀ {J Z : Type} [Fintype J] [Fintype Z] (Q : Matrix Z (Deck H J m) ℝ), Contractive Q →
      Angle.mass Q ≤ (K:ℝ)^p →
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ (U.card:ℝ) * exp (-(K:ℝ)^5999) ∧ Safe K n x V Q

theorem from_dispersion (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hc : 0 < c) (hn : 1 ≤ n) (hs : productScale K n * c^2 ≤ 1)
    (hH : Fintype.card H ≤ K^q) (hu : U.Nonempty) (hx : ∀ i ∈ U, en (x i) ≤ 1)
    (h : Dispersed (stake K) c U x) : Tested K n e q U x := by
  have hk := hb.real
  obtain ⟨hr,ht⟩ := room (by linarith) hc hs
  have hthin := cloud hb.large hc hu hx h
  intro m p hd J Z _ _ Q hq hm
  obtain ⟨V,hv,hsize,hv'⟩ := products hK he hb hd hH hr hn ht hthin hq hm
  have hm' : m ≤ K := le_trans ((Nat.le_mul_of_pos_left m (by decide : 0 < 2400)).trans
    ((Nat.le_add_left _ _).trans hd)) hb.exponent
  exact ⟨V,hv,hsize.trans (cost_small hk hm' U),hv'⟩

theorem Selection.both (h : Selection (stake K) f U T c x y)
    (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hn : 1 ≤ n) (hs : productScale K n * c^2 ≤ 1)
    (hH : Fintype.card H ≤ K^q) : Tested K n e q U x ∧ Tested K n e q T y :=
  ⟨from_dispersion hK he hb h.pos hn hs hH h.row h.left h.rows,
    from_dispersion hK he hb h.pos hn hs hH h.col h.right h.cols⟩

end LogRank.Canopy
