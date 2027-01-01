module

public import LogRank.CanopyFreeRate

/-! Dimension-free products preserve the original Safe predicate on the same set of labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H J Z X : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {x : X → H → ℝ}

theorem products {Q : Matrix Z (Deck H J m) ℝ}
    (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : p + 2400*m + 1 ≤ e)
    (hr : (K:ℝ)^4000 ≤ R) (hn : 1 ≤ n)
    (ht : (K:ℝ)^4000 * ((K:ℝ)^2400)^n ≤ R * (K:ℝ)^2400)
    (hx : ThinCloud K R U x) (hq : Contractive Q) (hm : Angle.mass Q ≤ (K:ℝ)^p) :
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ Canopy.cost U K m ∧ Safe K n x V Q := by
  have hk := hb.pos
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  induction m generalizing p Z with
  | zero =>
    refine ⟨U,Subset.rfl,by rw [sub_self]; unfold Canopy.cost; positivity,?_⟩
    intro i _ v hv
    rw [pow_zero,mul_one]
    have hh : test Q (branch x i v 0) ≤ 1 := (hq _).trans hv
    exact (pow_le_of_le_one (test_nonneg _ _) hh (by omega : n ≠ 0)).trans (test_mass _ hv)
  | succ m ih =>
    rw [Nat.mul_succ] at hd
    have h0 : p + 2401 ≤ e :=
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_left _ _) _) _).trans hd
    have h1 : p + 2400*m + 1 ≤ e :=
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_add_right _ _) _) _).trans hd
    have h2 : p+2400 + 2400*m + 1 ≤ e := by
      rw [Nat.add_assoc p, Nat.add_comm 2400]
      exact hd
    obtain ⟨A,B,hA,hB,hA',hB',_,hf⟩ :=
      selected (p := p) (L := Deck H J m) (Q := Q) hK he hb h0 hr hx hq hm
    have ha : Angle.mass A ≤ (K:ℝ)^p :=
      hA'.trans (((div_le_iff₀ hR).mpr
        (mul_le_mul_of_nonneg_left hr (Angle.mass_nn Q))).trans hm)
    have hb' : Angle.mass B ≤ (K:ℝ)^(p+2400) := by
      rw [pow_add]
      exact hB'.trans (mul_le_mul_of_nonneg_right hm (by positivity))
    obtain ⟨V,hv,hvc,hvs⟩ := ih (p := p) h1 hA ha
    obtain ⟨S,hs,hsc,hss⟩ := ih (p := p+2400) h2 hB hb'
    refine ⟨_,?_,both_cost (P := Fault K x Q A B) hv hs hvc hsc hf,
      branch_step hk hR ht hA' hB' hvs hss⟩
    exact inter_subset_left.trans (inter_subset_left.trans hv)

end LogRank.CanopyFree
