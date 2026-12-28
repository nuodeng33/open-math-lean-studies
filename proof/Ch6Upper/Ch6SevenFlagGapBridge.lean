module
public import Ch6Upper.Ch6SevenFlagExceptionalHistory

@[expose] public section
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
namespace MF25.SevenFlag
noncomputable section
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.unusedTactic false
variable {K : Type} [Field K] [CharZero K] {V : Space K} {f g v u : K[X]}
  {S : IntermediateField ℚ K} {D : Finset ℕ} {s : Finset K} {a b z : ℕ}

lemma second_known_ch6 (hf : Clean V f) (h : Defined S V) (piv : Pivots V D)
    (missing : f.natDegree-1 ∉ D) : f.nextCoeff ∈ S := by
  let v := C f.nextCoeff
  have recorded : Over S v := by
    apply over_of_killed
    intro t h₀
    have low (j : ℕ) (hj : f.natDegree ≤ j) : (act t f).coeff j = 0 := by
      rw [coeff_act]
      rcases hj.eq_or_lt with rfl|lt
      · rw [hf.normal.coeff_natDegree,h₀]
        rfl
      rw [coeff_eq_zero_of_natDegree_lt lt,map_zero]
      rfl
    have hnext : (act t f).coeff (f.natDegree-1) = 0 := by
      by_contra ne
      have le : (act t f).natDegree ≤ f.natDegree-1 :=
        natDegree_le_iff_coeff_eq_zero.mpr fun j hj => low j (by omega)
      have he := le_antisymm le (le_natDegree_of_ne_zero ne)
      exact missing (he ▸ piv.mem (h S le_rfl t f hf.mem)
        (fun h => ne (by rw [h,coeff_zero])))
    rw [coeff_act,←nextCoeff_of_natDegree_pos hf.positive] at hnext
    ext i
    rw [coeff_act,coeff_zero]
    unfold v
    rw [coeff_C]
    split
    · exact hnext
    rw [map_zero]
    rfl
  simpa [v] using recorded 0

lemma gap_record_ch6 (hf : Clean V f) (hg : Clean V g) (h : Defined (generated s) V)
    (piv : Pivots V D) (hv : v ∈ V) (mon : u.Monic)
    (eu : u = (f*g-v).leadingCoeff⁻¹ • (f*g-v)) (ez : u.natDegree = z)
    (rows : ∀ j ∈ D, u.coeff j = 0) :
    ∃ t : Finset K, t.card ≤ s.card + (gaps D f.natDegree g.natDegree z).card ∧
      Defined (generated t) (adjoin V u) := by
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
        exact hs ((generated s).add_mem (second_known_ch6 hf h piv mf) (second_known_ch6 hg h piv mg))
    · rw [eq,mon.coeff_natDegree]
      exact (generated t).one_mem
    rw [coeff_eq_zero_of_natDegree_lt gt]
    exact (generated t).zero_mem
  exact ⟨t,(Finset.card_union_le ..).trans (Nat.add_le_add_left Finset.card_image_le _),
    (h.mono hs).extend recorded⟩

#print axioms gap_record_ch6

end
end MF25.SevenFlag
