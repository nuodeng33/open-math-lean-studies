module

public import LogRank.CanopyStep

/-! Every product over the same large set, with arbitrary repeated indices and arbitrary final unit vector. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Canopy

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {H J X Y Z : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {T W : Finset Y} {K : ℕ} {c R δ L : ℝ}


variable {k n d e g p q m : ℕ}

variable {x : X → H → ℝ}

theorem products {Q : Matrix Z (Deck H J m) ℝ}
    (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : q + p + 2400*m ≤ e) (hH : Fintype.card H ≤ K^q)
    (hr : (K:ℝ)^4000 ≤ R) (hn : 1 ≤ n)
    (ht : (K:ℝ)^4000 * ((K:ℝ)^2400)^n ≤ R * (K:ℝ)^2400)
    (hx : ThinCloud K R U x) (hq : Contractive Q) (hm : Angle.mass Q ≤ (K:ℝ)^p) :
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ cost U K m ∧ Safe K n x V Q := by
  have hk := hb.pos
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  induction m generalizing p Z with
  | zero =>
    refine ⟨U,Subset.rfl,by rw [sub_self]; unfold cost; positivity,?_⟩
    intro i _ v hv
    rw [pow_zero,mul_one]
    have hh : test Q (branch x i v 0) ≤ 1 := (hq _).trans hv
    exact (pow_le_of_le_one (test_nonneg _ _) hh (by omega : n ≠ 0)).trans (test_mass _ hv)
  | succ m ih =>
    rw [Nat.mul_succ] at hd
    have h0 : q + p + 2400 ≤ e := le_trans
      (Nat.add_le_add_left (Nat.le_add_left _ _) _) hd
    have h1 : q + p + 2400*m ≤ e := le_trans
      (Nat.add_le_add_left (Nat.le_add_right _ _) _) hd
    have h2 : q + (p+2400) + 2400*m ≤ e := by
      rw [← Nat.add_assoc q p, Nat.add_assoc (q+p), Nat.add_comm 2400]
      exact hd
    obtain ⟨A,B,hA,hB,hA',hB',hf⟩ :=
      CanopySplit.split (q := q) (p := p) (L := Deck H J m) (Q := Q) hK he hb h0 hH hr hx hq hm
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

end LogRank.Canopy
