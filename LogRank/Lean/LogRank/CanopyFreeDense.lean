module

public import LogRank.CanopyFreeReserve

/-! Recursive dense estimates only need the left and output price at the first level. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyFree

open Finset Real Matrix Jet Moment Module Compression Canopy
open scoped Classical
variable {K d e g p m n : ℕ} {R a b δ : ℝ}

variable {H J Z X : Type} [Fintype H] [Fintype J] [Fintype Z]
    {U V : Finset X} {x : X → H → ℝ}

theorem dense_reserved {Q : Matrix Z (Deck H J m) ℝ}
    (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : p+2401 ≤ e)
    (hr : (K:ℝ)^4000 ≤ R) (hx : ThinCloud K R U x)
    (hq : Contractive Q) (hm : Angle.mass Q ≤ (K:ℝ)^p) :
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ Canopy.cost U K m ∧ Guard K R x V Q := by
  have hk := hb.pos
  have hR : 0 < R := lt_of_lt_of_le (by positivity) hr
  induction m generalizing Z with
  | zero =>
    refine ⟨U,Subset.rfl,by rw [sub_self]; unfold Canopy.cost; positivity,?_⟩
    intro i _ v hv
    rw [show reserve K 0 = 0 by simp [reserve],add_zero]
    simp only [high,pow_zero,sub_self,zero_mul,one_mul,add_zero]
    exact test_mass Q hv
  | succ m ih =>
    obtain ⟨A,B,hA,hB,hA',_,hal,hf⟩ :=
      selected (L := Deck H J m) (Q := Q) hK he hb hd hr hx hq hm
    have ha : Angle.mass A ≤ (K:ℝ)^p :=
      hA'.trans (((div_le_iff₀ hR).mpr
        (mul_le_mul_of_nonneg_left hr (Angle.mass_nn Q))).trans hm)
    obtain ⟨V,hv,hvc,hvs⟩ := ih hA ha
    refine ⟨_,?_,both_cost (P := Fault K x Q A B) hv hv hvc hvc hf,?_⟩
    · exact inter_subset_left.trans (inter_subset_left.trans hv)
    intro i hi v hv'
    obtain ⟨_,hj⟩ := mem_inter.mp (hi m (by omega))
    have hx' : Paid K (test Q (branch x i v (m+1))) (test A (branch x i v m)) (test B (branch x i v m)) :=
      of_not_not fun hg => (mem_filter.mp hj).2 ⟨branch x i v m,hg⟩
    have ht : Uses V m i := hi.prev (inter_subset_left.trans inter_subset_left)
    have hz : test B (branch x i v m) ≤ 1 := (hB _).trans
      (branch_unit hx i (fun _ hs => hv (ht _ hs)) hv')
    have hy : Uses U (m+1) i := fun a ha => hv (mem_inter.mp (mem_inter.mp (hi a ha)).1).1
    have hq' : test Q (branch x i v (m+1)) ≤ 1 :=
      (hq _).trans (branch_unit hx i hy hv')
    exact (reserved_step hq' hz hal hx' (hvs i ht v hv')).trans
      (high_step (K := K) (m := m) hR hA')

theorem dense_products {Q : Matrix Z (Deck H J m) ℝ}
    (hK : 2^256 ≤ K) (he : e^8 ≤ K) (hb : Pulse.Budget d e g K)
    (hd : p+2401 ≤ e)
    (hr : (K:ℝ)^4000 ≤ R) (hx : ThinCloud K R U x)
    (hq : Contractive Q) (hm : Angle.mass Q ≤ (K:ℝ)^p) :
    ∃ V ⊆ U, (U.card:ℝ) - V.card ≤ Canopy.cost U K m ∧ DenseSafe K R x V Q := by
  obtain ⟨V,hv,hc,h⟩ := dense_reserved hK he hb hd hr hx hq hm
  refine ⟨V,hv,hc,?_⟩
  intro i hi v hv'
  have hn : 0 ≤ reserve K m := by unfold reserve; split <;> positivity
  exact (le_add_of_nonneg_right hn).trans (h i hi v hv')

end LogRank.CanopyFree
