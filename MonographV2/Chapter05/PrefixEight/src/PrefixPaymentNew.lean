import KhanBounds.Necessary

/-! The original fee estimate with *new* field generators separated
from the old set. This is needed to charge the prefix dimension only once. -/

namespace MF25.PrefixFreedom
open Polynomial MultiplicationBudget MultiplicationBudget.KhanBounds
open MultiplicationBudget.ReverseBounds MultiplicationBudget.BudgetAsymptotics.Circuit
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharZero K] {V : Space K} {p f g v u : K[X]}
  {D : Finset ℕ} {s : Finset K} {a b e z n m r : ℕ}

theorem record_pair_new (hf : Clean V f) (hg : Clean V g) (h : Defined (generated s) V)
    (piv : Pivots V D) (hv : v ∈ V) (cap : (f*g-v).natDegree ≤ z) :
    ∃ t : Finset K, t.card ≤ (lower D f.natDegree).card +
      (free D f.natDegree g.natDegree z).card ∧ Defined (generated (s∪t)) (adjoin V (f*g)) := by
  classical
  let A := (lower D f.natDegree).image f.coeff
  let B := (free D f.natDegree g.natDegree z).image g.coeff
  let t := s ∪ A ∪ B
  have hs : s ⊆ t := Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left
  have ht := h.mono (generated_mono hs)
  have fp := hf.known ht piv (fun _ hj =>
    in_generated (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f.coeff hj))))
  have gp := partner hg ht piv fp hf.normal.ne_zero hv cap (fun _ hj =>
    in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem g.coeff hj)))
  refine ⟨A∪B,(Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le),?_⟩
  rw [← Finset.union_assoc]
  exact ht.extend (fp.mul gp)

lemma gap_record_new (hf : Clean V f) (hg : Clean V g) (h : Defined (generated s) V)
    (piv : Pivots V D) (hv : v ∈ V) (mon : u.Monic)
    (eu : u = (f*g-v).leadingCoeff⁻¹ • (f*g-v)) (ez : u.natDegree = z)
    (rows : ∀ j ∈ D, u.coeff j = 0) :
    ∃ t : Finset K, t.card ≤ (gaps D f.natDegree g.natDegree z).card ∧
      Defined (generated (s∪t)) (adjoin V u) := by
  classical
  let t := s ∪ (gaps D f.natDegree g.natDegree z).image u.coeff
  have hs := generated_mono (show s ⊆ t from Finset.subset_union_left)
  have recorded : Over (generated t) u := by
    intro j
    rcases lt_trichotomy j u.natDegree with lt|eq|gt
    · rw [ez] at lt
      by_cases mem : j ∈ D
      · rw [rows _ mem]
        exact (generated t).zero_mem
      by_cases low : j < cutoff D f.natDegree g.natDegree z
      · exact in_generated (Finset.mem_union_right _ (Finset.mem_image_of_mem u.coeff
          (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr low,mem⟩)))
      unfold cutoff at low
      split at low
      case isFalse => contradiction
      next htop =>
        obtain ⟨dg,mf,mg,small⟩ := htop
        have prod : (f*g).natDegree = z :=
          (natDegree_mul hf.normal.ne_zero hg.normal.ne_zero).trans dg.symm
        have l : v.natDegree < j := by
          by_cases vn : v = 0
          · have := hf.positive
            have := hg.positive
            rw [vn,natDegree_zero]
            omega
          have := small _ (piv.mem hv vn)
          omega
        have hx : (f*g-v).leadingCoeff = 1 :=
          (leadingCoeff_sub_of_degree_lt (degree_lt_degree (l.trans (lt.trans_eq prod.symm)))).trans
            (hf.normal.mul hg.normal).leadingCoeff
        rw [eu,hx,inv_one,one_smul,coeff_sub,coeff_eq_zero_of_natDegree_lt l,sub_zero,
          show j = (f*g).natDegree-1 by omega,←nextCoeff_of_natDegree_pos (by omega),
          hf.normal.nextCoeff_mul hg.normal]
        exact hs ((generated s).add_mem (second_known hf h piv mf) (second_known hg h piv mg))
    · rw [eq,mon.coeff_natDegree]
      exact (generated t).one_mem
    rw [coeff_eq_zero_of_natDegree_lt gt]
    exact (generated t).zero_mem
  exact ⟨_, Finset.card_image_le,(h.mono hs).extend recorded⟩

lemma pay_both_new (hf : Clean V f) (hg : Clean V g) (piv : Pivots V D)
    (hv : v ∈ V) (h : Defined (generated s) V) (hd : D.card = n+2) (hz : 0 ∈ D)
    (cap : (f*g-v).natDegree ≤ z) :
    ∃ t : Finset K, t.card + (rank D f.natDegree + rank D g.natDegree +
      (forced D f.natDegree g.natDegree z).card) ≤ 2*n ∧
      Defined (generated (s∪t)) (adjoin V (f*g)) := by
  obtain ⟨t,le,df⟩ := record_pair_new hf hg h piv hv cap
  have h₁ := lower_card hd hz (piv.mem hf.mem hf.normal.ne_zero) hf.positive
  have h₂ := lower_card hd hz (piv.mem hg.mem hg.normal.ne_zero) hg.positive
  have h₃ := free_card D f.natDegree g.natDegree z
  exact ⟨t,by omega,df⟩

theorem pay_fee_new (hf : Clean V f) (hg : Clean V g) (piv : Pivots V D)
    (hv : v ∈ V) (h : Defined (generated s) V) (hd : D.card = n+2) (hz : 0 ∈ D)
    (cap : (f*g-v).natDegree = z) (mon : u.Monic)
    (eu : u = (f*g-v).leadingCoeff⁻¹ • (f*g-v)) (ez : u.natDegree = z)
    (rows : ∀ j ∈ D, u.coeff j = 0) (adj : adjoin V (f*g) = adjoin V u) :
    ∃ t : Finset K, t.card + fee D n f.natDegree g.natDegree z ≤ 2*n ∧
      Defined (generated (s∪t)) (adjoin V (f*g)) := by
  obtain ⟨t,ct,dt⟩ := pay_both_new hf hg piv hv h hd hz cap.le
  obtain ⟨w,cw,dw⟩ := pay_both_new hg hf piv hv h hd hz (z := z)
    (by rw [mul_comm];exact cap.le)
  obtain ⟨b,cb,db⟩ := gap_record_new hf hg h piv hv mon eu ez rows
  rw [mul_comm] at dw
  rw [←adj] at db
  unfold fee
  rcases le_total t.card w.card with le|le
  · rcases le_total t.card b.card with small|small
    · exact ⟨t,by omega,dt⟩
    exact ⟨b,by omega,db⟩
  rcases le_total w.card b.card with small|small
  · exact ⟨w,by omega,dw⟩
  exact ⟨b,by omega,db⟩

#print axioms pay_fee_new
end
end MF25.PrefixFreedom
