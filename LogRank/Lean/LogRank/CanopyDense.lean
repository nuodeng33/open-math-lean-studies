module

public import LogRank.CanopyHigh

/-! A second estimate keeps the rank cost linear for arbitrarily many input factors. -/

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

def DenseSafe (K : ℕ) (R : ℝ) (x : X → H → ℝ) (V : Finset X)
    (Q : Matrix Z (Deck H J m) ℝ) : Prop :=
  ∀ i : ℕ → X, Uses V m i → ∀ v : J → ℝ, en v ≤ 1 →
    test Q (branch x i v m) ≤ high K R m (Angle.mass Q)

theorem dense_products {Q : Matrix Z (Deck H J m) ℝ}
    (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : q+p+2400 ≤ e) (hH : Fintype.card H ≤ K^q)
    (hr : (K:ℝ)^4000 ≤ R) (hx : ThinCloud K R U x)
    (hq : Contractive Q) (hm : Angle.mass Q ≤ (K:ℝ)^p) :
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ cost U K m ∧ DenseSafe K R x V Q := by
  have hk := hb.pos
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  induction m generalizing Z with
  | zero =>
    refine ⟨U,Subset.rfl,by rw [sub_self]; unfold cost; positivity,?_⟩
    intro i _ v hv
    simp only [high,pow_zero,sub_self,zero_mul,one_mul,add_zero]
    exact test_mass _ hv
  | succ m ih =>
    obtain ⟨A,B,hA,hB,hA',_,hf⟩ :=
      CanopySplit.split (L := Deck H J m) (Q := Q) hK he hb hd hH hr hx hq hm
    have ha : Angle.mass A ≤ (K:ℝ)^p :=
      hA'.trans (((div_le_iff₀ hR).mpr
        (mul_le_mul_of_nonneg_left hr (Angle.mass_nn Q))).trans hm)
    obtain ⟨V,hv,hvc,hvs⟩ := ih hA ha
    refine ⟨_,?_,both_cost (P := Fault K x Q A B) hv hv hvc hvc hf,?_⟩
    · exact inter_subset_left.trans (inter_subset_left.trans hv)
    intro i hi v hv'
    obtain ⟨_,hj⟩ := mem_inter.mp (hi m (by omega))
    have hx' := le_of_not_gt fun hg => (mem_filter.mp hj).2 ⟨branch x i v m,hg⟩
    have ht : Uses V m i := hi.prev (inter_subset_left.trans inter_subset_left)
    have hz : test B (branch x i v m) ≤ 1 := (hB _).trans
      (branch_unit hx i (fun _ hs => hv (ht _ hs)) hv')
    refine hx'.trans (le_trans ?_ (high_step (K := K) (m := m) hR hA'))
    exact add_le_add (mul_le_mul_of_nonneg_left (hvs i ht v hv') (by norm_num))
      (mul_le_of_le_one_right (by positivity) hz)

end LogRank.Canopy
