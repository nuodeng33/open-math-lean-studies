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
variable {K : Type} [Field K] {V : Space K} {D : Finset ℕ} {p q : K[X]}
  {a b z : ℕ}

lemma kill_rows_ch6 (piv : Pivots V D) (hn : p.natDegree ∉ D) (n : ℕ)
    (h : ∀ j ∈ D, n ≤ j → p.coeff j = 0) :
    ∃ q ∈ V, (p-q).natDegree = p.natDegree ∧ ∀ j ∈ D, (p-q).coeff j = 0 := by
  induction n generalizing p with
  | zero => exact ⟨0,V.zero_mem,by simp,by simpa using h⟩
  | succ n ih =>
    by_cases hit : n ∈ D ∧ p.coeff n ≠ 0
    case neg =>
      refine ih hn ?_
      intro j hj hj'
      rcases hj'.eq_or_lt with rfl|lt
      · exact not_ne_iff.mp fun ne => hit ⟨hj,ne⟩
      exact h j hj lt
    have lt : n < p.natDegree := lt_of_le_of_ne
      (le_natDegree_of_ne_zero hit.2) (fun he => hn (he ▸ hit.1))
    obtain ⟨u,hu,nu,du⟩ := (piv n).mp hit.1
    let v := (p.coeff n/u.leadingCoeff) • u
    have hv : v ∈ V := V.smul_mem _ hu
    have dv : v.natDegree ≤ n := (natDegree_smul_le ..).trans_eq du
    have ev : (p-v).natDegree = p.natDegree := natDegree_sub_eq_left_of_natDegree_lt
      (dv.trans_lt lt)
    have rows (j : ℕ) (hj : j ∈ D) (le : n ≤ j) : (p-v).coeff j = 0 := by
      rw [coeff_sub]
      rcases le.eq_or_lt with rfl|hj'
      · unfold v
        rw [smul_eq_C_mul,coeff_C_mul,←du,coeff_natDegree,
          div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr nu),sub_self]
      rw [h j hj hj',coeff_eq_zero_of_natDegree_lt (dv.trans_lt hj'),sub_zero]
    obtain ⟨w,hw,eq,hw'⟩ := ih (by rwa [ev]) rows
    refine ⟨v+w,V.add_mem hv hw,?_,?_⟩
    · rw [←sub_sub,eq,ev]
    rwa [←sub_sub]

lemma monic_remainder_ch6 (piv : Pivots V D) (hp : p ∉ V) (hz : 0 ∈ D) :
    ∃ (v : K[X]) (u : K[X]), v ∈ V ∧ (p-v).natDegree ∉ D ∧
      (p-v).natDegree ≤ p.natDegree ∧ u.Monic ∧
      u = (p-v).leadingCoeff⁻¹ • (p-v) ∧ u.natDegree = (p-v).natDegree ∧
      (∀ j ∈ D, u.coeff j = 0) ∧ adjoin V p = adjoin V u ∧
      Pivots (adjoin V p) (insert (p-v).natDegree D) := by
  obtain ⟨w,hw,nw,dw,hw'⟩ := piv.reduce hp
  have kill : ∀ j ∈ D, (p-w).natDegree + 1 ≤ j → (p-w).coeff j = 0 :=
    fun j _ hj => coeff_eq_zero_of_natDegree_lt hj
  obtain ⟨v,hv,dv,rows⟩ := kill_rows_ch6 piv nw _ kill
  rw [sub_sub] at dv rows
  let f := p-(w+v)
  have nf : f ≠ 0 := by
    intro he
    exact nw ((dv.symm.trans (show f.natDegree = 0 by rw [he,natDegree_zero])).symm ▸ hz)
  have nl := leadingCoeff_ne_zero.mpr nf
  let u := f.leadingCoeff⁻¹ • f
  have mon : u.Monic := by
    rw [Monic.def]
    simp only [u,smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ nl]
  refine ⟨w+v,u,V.add_mem hw hv,by rwa [dv],dv.trans_le dw,mon,rfl,
    natDegree_smul f (inv_ne_zero nl),?_,?_,by rwa [dv]⟩
  · intro j hj
    simp only [u,f,smul_eq_C_mul,coeff_C_mul,rows j hj,mul_zero]
  rw [adjoin_sub _ (V.add_mem hw hv)]
  unfold adjoin u
  rw [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero nl))]

#print axioms monic_remainder_ch6

end
end MF25.SevenFlag
