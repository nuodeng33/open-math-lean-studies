module

public import LogRank.CanopyFreeDense
public import LogRank.CanopyBounds

/-! One unit of the dimension exponent works for both sides, irrespective of the physical dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H J Z X : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {x : X → H → ℝ}

variable {Y : Type} {y : Y → H → ℝ} {T : Finset Y} {f : X → Y → Bool} {c : ℝ}

theorem from_dispersion (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hc : 0 < c) (hn : 1 ≤ n) (hs : productScale K n * c^2 ≤ 1)
    (hu : U.Nonempty) (hx : ∀ i ∈ U, en (x i) ≤ 1)
    (h : Dispersed (stake K) c U x) : Tested K n e 1 U x := by
  have hk := hb.real
  obtain ⟨hr,ht⟩ := room (by linarith) hc hs
  have hthin := cloud hb.large hc hu hx h
  intro m p hd J Z _ _ Q hq hm
  rw [Nat.add_assoc 1,Nat.add_comm 1] at hd
  obtain ⟨V,hv,hsize,hv'⟩ := products hK he hb hd hr hn ht hthin hq hm
  have hm' : m ≤ K := le_trans ((Nat.le_mul_of_pos_left m (by decide : 0 < 2400)).trans
    ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans hd))) hb.exponent
  exact ⟨V,hv,hsize.trans (cost_small hk hm' U),hv'⟩

theorem both_rates (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hc : 0 < c) (hn : 1 ≤ n) (hs : productScale K n * c^2 ≤ 1)
    (hu : U.Nonempty) (hx : ∀ i ∈ U, en (x i) ≤ 1)
    (h : Dispersed (stake K) c U x) : Bounds K n e 1 (radius K c) U x := by
  have hk := hb.real
  have hthin := cloud hb.large hc hu hx h
  refine ⟨hthin,from_dispersion hK he hb hc hn hs hu hx h,?_⟩
  intro l p hl hd J Z _ _ Q hq hm
  have hR := (room (by linarith : 1 ≤ (K:ℝ)) hc hs).1
  rw [Nat.add_assoc 1,Nat.add_comm 1, Nat.add_assoc p] at hd
  obtain ⟨V,hv,hsize,hv'⟩ := dense_products hK he hb hd hR hthin hq hm
  exact ⟨V,hv,hsize.trans (cost_small hk hl U),hv'⟩

theorem both (h : Selection (stake K) f U T c x y)
    (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hn : 1 ≤ n) (hs : productScale K n * c^2 ≤ 1) :
    Bounds K n e 1 (radius K c) U x ∧ Bounds K n e 1 (radius K c) T y :=
  ⟨both_rates hK he hb h.pos hn hs h.row h.left h.rows,
    both_rates hK he hb h.pos hn hs h.col h.right h.cols⟩

end LogRank.CanopyFree
