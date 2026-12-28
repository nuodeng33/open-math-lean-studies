module

public import AResultantGenericBase.Specialize

/-! From an actual nonzero finite product back to the hypotheses of Count. -/
@[expose] public section
namespace MultiplicationBudget.AResultant.Generic
open Polynomial
noncomputable section

variable {R : Type*} [CommRing R]

theorem integralQ_degree (r c : R[X]) (u : R) (hu : IsUnit u)
    (hm : (C u*c).Monic) (hc : c.natDegree=2) (hr : r.natDegree≤38) :
    (integralQ r c u).natDegree≤22 := by
  have hd : ((C u*c)^8).natDegree=16 := by
    rw [hm.natDegree_pow,natDegree_C_mul_of_isUnit hu,hc]
  unfold integralQ
  refine natDegree_mul_le.trans ?_
  have hC : ((C u)^8).natDegree=0 := by rw [←C_pow,natDegree_C]
  rw [hC,zero_add,natDegree_divByMonic _ (hm.pow 8),hd]
  omega

variable {K : Type*} [Field K] [CharZero K]

theorem conditions_of_goodProduct (q c : K[X])
    (hqle : q.natDegree≤22) (hcle : c.natDegree≤2) (h : goodProduct q c ≠ 0) :
    q.natDegree=22 ∧ c.natDegree=2 ∧ IsCoprime q c ∧ q.Separable ∧ c.Separable := by
  simp only [goodProduct,mul_ne_zero_iff] at h
  rcases h with ⟨⟨⟨⟨hqcoeff,hccoeff⟩,hr1⟩,hr2⟩,hr3⟩
  have hqdeg : q.natDegree=22 := natDegree_eq_of_le_of_coeff_ne_zero hqle hqcoeff
  have hcdeg : c.natDegree=2 := natDegree_eq_of_le_of_coeff_ne_zero hcle hccoeff
  have hqne : q ≠ 0 := by intro hz; simp [hz] at hqdeg
  have hcne : c ≠ 0 := by intro hz; simp [hz] at hcdeg
  have hqd : q.derivative.natDegree=21 := by rw [natDegree_derivative,hqdeg]
  have hcd : c.derivative.natDegree=1 := by rw [natDegree_derivative,hcdeg]
  refine ⟨hqdeg,hcdeg,?_,?_,?_⟩
  · by_contra hn
    apply hr1
    rw [←hqdeg,←hcdeg]
    exact resultant_eq_zero_iff.mpr ⟨Or.inl hqne,hn⟩
  · by_contra hn
    apply hr2
    rw [←hqdeg,←hqd]
    exact resultant_eq_zero_iff.mpr ⟨Or.inl hqne,hn⟩
  · by_contra hn
    apply hr3
    rw [←hcdeg,←hcd]
    exact resultant_eq_zero_iff.mpr ⟨Or.inl hcne,hn⟩

/-- No circularity: the monic quotient degree bound precedes the test certifying
coprimality of c and its derivative, which in turn identifies it with Pencil.Q. -/
theorem pencil_conditions_of_goodProduct (p : Pencil K) (u : K) (hu : u ≠ 0)
    (hm : (C u*p.c).Monic) (hb : p.Bounds)
    (hg : goodProduct (integralQ p.res p.c u) p.c ≠ 0) :
    p.Q.natDegree=22 ∧ IsCoprime p.Q p.c ∧ p.Q.Separable ∧ IsCoprime p.c p.c.derivative := by
  have hqle := integralQ_degree p.res p.c u (isUnit_iff_ne_zero.mpr hu) hm hb.c (p.res_degree hb)
  obtain ⟨hqd,_,hqc,hqs,hcs⟩ := conditions_of_goodProduct _ _ hqle hb.c.le hg
  have he : integralQ p.res p.c u = p.Q := integralQ_eq_Pencil _ _ hu hm hb hcs
  rw [he] at hqd hqc hqs
  exact ⟨hqd,hqc,hqs,hcs⟩

end
end MultiplicationBudget.AResultant.Generic
