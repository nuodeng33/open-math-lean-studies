module
public import Ch6Upper.Ch6SevenFlagTraceExtraction

@[expose] public section

namespace MF25.SevenFlag
open Polynomial MultiplicationBudget
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section
variable {K : Type} [Field K] [CharZero K]
  {V : Space K} {s : State} {T : Finset K}

/-- The exceptional loss-three payment is now derived from the
actual first four recorded normalized gates. All old products and
rows occur in the very same actual register V. -/
theorem exceptional_payment_from_trail (h : ActualTrail V s)
    (hs : s∈states 4) (hD : s.old={0,1,2,4,8,16})
    (df : Defined (generated T) V)
    {f g v u : K[X]} (data : NormalizedStep V s.old f g v u)
    (hf : f.natDegree=8) (hg : g.natDegree=8) :
    ∃ U : Finset K,U.card+3≤T.card+8 ∧ Defined (generated U) (adjoin V (f*g)) := by
  classical
  have ep := exceptional_path hs hD
  have piv := h.pivots
  rw [hD] at piv
  have e2 : s.path=[]++[(1,1,2)]++[(2,2,4),(4,4,8),(8,8,16)] := by simpa [firstFourDoublings] using ep
  have e4 : s.path=[(1,1,2)]++[(2,2,4)]++[(4,4,8),(8,8,16)] := by simpa [firstFourDoublings] using ep
  have e8 : s.path=[(1,1,2),(2,2,4)]++[(4,4,8)]++[(8,8,16)] := by simpa [firstFourDoublings] using ep
  obtain ⟨_,_,S,_,_,_,hS,_,_,_,mS,_,_,dS,rS,_⟩ :=
    actual_doubling_row h e2 (by decide) (by intro d hd; simp [initialPivots] at hd; omega)
  have hSX : S=X^2 := by
    have h0 := rS 0 (by decide)
    have h1 := rS 1 (by decide)
    have h2 : S.coeff 2=1 := dS ▸ mS.coeff_natDegree
    ext j
    by_cases hj : j<3
    · interval_cases j <;> simp [coeff_X_pow,h0,h1,h2]
    · have hgt : S.natDegree<j := by omega
      have hne : j≠2 := by omega
      simp [coeff_X_pow,hne,coeff_eq_zero_of_natDegree_lt hgt]
  have h2 : (X^2:K[X])∈V := hSX ▸ hS
  obtain ⟨_,_,Q,_,_,_,hQ,_,_,_,mQ,_,_,dQ,rQ,_⟩ :=
    actual_doubling_row h e4 (by decide) (by intro d hd; simp [initialPivots] at hd; omega)
  have hQ0 := rQ 0 (by decide)
  have hQ1 := rQ 1 (by decide)
  have hQ2 := rQ 2 (by decide)
  have hQ4 : Q.coeff 4=1 := dQ ▸ mQ.coeff_natDegree
  have hQt : Q=X^4+C (Q.coeff 3)*X^3 := by
    ext j
    by_cases hj : j<5
    · interval_cases j <;> simp [coeff_X_pow,hQ0,hQ1,hQ2,hQ4]
    · have hgt : Q.natDegree<j := by omega
      have hne3 : j≠3 := by omega
      have hne4 : j≠4 := by omega
      simp [coeff_X_pow,hne3,hne4,coeff_eq_zero_of_natDegree_lt hgt]
  have hQzero : ∀ j∈({0,1,2,4,8,16}:Finset ℕ),j≠4→Q.coeff j=0 := by
    intro j hj hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hQ0
    · exact hQ1
    · exact hQ2
    · contradiction
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  obtain ⟨f4,g4,A,w,hf4,hg4,hA,hw,mf4,mg4,mA,df4,dg4,dA,rA,hpaid⟩ :=
    actual_doubling_row h e8 (by decide) (by intro d hd; simp [initialPivots] at hd; omega)
  have hAzero : ∀ j∈({0,1,2,4,8,16}:Finset ℕ),j≠8→A.coeff j=0 := by
    intro j hj hn
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl
    · exact rA 0 (by decide)
    · exact rA 1 (by decide)
    · exact rA 2 (by decide)
    · exact rA 4 (by decide)
    · contradiction
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  have hp16 : (8,8,8+8)∈s.path := by rw [ep]; decide
  obtain ⟨F,G,hF,hG,mF,mG,dF,dG,hFG⟩ := h.paid hp16
  exact exceptional_payment df piv h.inputs_mem.1 h.inputs_mem.2 h2 hQ mQ dQ hQzero
    hA mA dA hAzero (Q.coeff 3) hQt f4 g4 w hf4 hg4 hw mf4 mg4 df4 dg4 hpaid
    F G f g hF hG data.left.mem data.right.mem mF mG data.left.normal data.right.normal
    dF dG hf hg hFG data.outside

#print axioms exceptional_payment_from_trail
end
end MF25.SevenFlag
