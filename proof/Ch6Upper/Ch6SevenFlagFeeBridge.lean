module
public import Ch6Upper.Ch6SevenFlagPaymentBridge
public import Ch6Upper.Ch6SevenFlagGapBridge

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
  {D : Finset ℕ} {s : Finset K} {a b z n : ℕ}

lemma pay_both_ch6 (hf : Clean V f) (hg : Clean V g) (piv : Pivots V D)
    (hv : v ∈ V) (h : Defined (generated s) V) (hd : D.card = n+2) (hz : 0 ∈ D)
    (cap : (f*g-v).natDegree ≤ z) :
    ∃ t : Finset K, t.card + (rank D f.natDegree + rank D g.natDegree +
      (forced D f.natDegree g.natDegree z).card) ≤ s.card + 2*n ∧
      Defined (generated t) (adjoin V (f*g)) := by
  obtain ⟨t,le,df⟩ := record_pair_ch6 hf hg h piv hv cap
  have h₁ := lower_card hd hz (piv.mem hf.mem hf.normal.ne_zero) hf.positive
  have h₂ := lower_card hd hz (piv.mem hg.mem hg.normal.ne_zero) hg.positive
  have h₃ := free_card D f.natDegree g.natDegree z
  exact ⟨t,by omega,df⟩

theorem pay_fee_ch6 (hf : Clean V f) (hg : Clean V g) (piv : Pivots V D)
    (hv : v ∈ V) (h : Defined (generated s) V) (hd : D.card = n+2) (hz : 0 ∈ D)
    (cap : (f*g-v).natDegree = z) (mon : u.Monic)
    (eu : u = (f*g-v).leadingCoeff⁻¹ • (f*g-v)) (ez : u.natDegree = z)
    (rows : ∀ j ∈ D, u.coeff j = 0) (adj : adjoin V (f*g) = adjoin V u) :
    ∃ t : Finset K, t.card + fee D n f.natDegree g.natDegree z ≤ s.card + 2*n ∧
      Defined (generated t) (adjoin V (f*g)) := by
  obtain ⟨t,ct,dt⟩ := pay_both_ch6 hf hg piv hv h hd hz cap.le
  obtain ⟨w,cw,dw⟩ := pay_both_ch6 hg hf piv hv h hd hz (z := z)
    (by rw [mul_comm];exact cap.le)
  obtain ⟨b,cb,db⟩ := gap_record_ch6 hf hg h piv hv mon eu ez rows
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

#print axioms pay_fee_ch6

end
end MF25.SevenFlag
