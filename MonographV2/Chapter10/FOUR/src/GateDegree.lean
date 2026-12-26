import FullDegree
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
open scoped BigOperators
namespace MF01.General
noncomputable section

lemma line_degree_cap (j : ℕ) (w : ℕ → Poly) (a : ℕ → ℝ) (n : ℕ)
    (hw : ∀ i < j+2, (w i).natDegree ≤ n) :
    (line j w (row a)).natDegree ≤ n := by
  unfold line
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_le _ _).trans (hw i (Finset.mem_range.mp hi))

/-- Each current register obeys the degree cap, and all strictly earlier
registers have strictly smaller degree than the current maximal cap. -/
theorem wire_degree_caps (c : ℕ → ℕ → ℝ) (j : ℕ) :
    (∀ i < j+2, (wire X (weights c) j i).natDegree ≤ 2^j) ∧
    (∀ i < j+1, (wire X (weights c) j i).natDegree < 2^j) := by
  induction j with
  | zero =>
    constructor
    · intro i hi
      have h : i=0 ∨ i=1 := by omega
      rcases h with rfl|rfl <;> simp [wire]
    · intro i hi
      have h : i=0 := by omega
      subst i
      simp [wire]
  | succ j ih =>
    have hL := line_degree_cap j (wire X (weights c) j) (c (2*j)) (2^j) ih.1
    have hR := line_degree_cap j (wire X (weights c) j) (c (2*j+1)) (2^j) ih.1
    have hpow : (2:ℕ)^j < 2^(j+1) := pow_lt_pow_right₀ (by decide) (by omega)
    constructor
    · intro i hi
      simp only [wire]
      split
      · rw [pow_succ]
        exact natDegree_mul_le.trans (by
          rw [show (2:ℕ)^j*2 = 2^j+2^j by omega]
          exact Nat.add_le_add hL hR)
      · exact (ih.1 i (by omega)).trans hpow.le
    · intro i hi
      simp only [wire]
      split
      · omega
      · exact (ih.1 i (by omega)).trans_lt hpow

def topWire (c : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  (wire X (weights c) j (j+1)).coeff (2^j)

def operandTop (c : ℕ → ℕ → ℝ) (j b : ℕ) : ℝ :=
  c (2*j+b) (j+1) * topWire c j

lemma line_top (c : ℕ → ℕ → ℝ) (j : ℕ) (a : ℕ → ℝ) :
    (line j (wire X (weights c) j) (row a)).coeff (2^j) = a (j+1) * topWire c j := by
  unfold line topWire
  rw [finsetSum_coeff,show j+2 = j+1+1 by omega,Finset.sum_range_succ]
  have hz : ∑ i ∈ Finset.range (j+1), (row a i * wire X (weights c) j i).coeff (2^j) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [row,coeff_C_mul,coeff_eq_zero_of_natDegree_lt ((wire_degree_caps c j).2 i (Finset.mem_range.mp hi)),mul_zero]
  rw [hz,zero_add,row,coeff_C_mul]

theorem topWire_succ (c : ℕ → ℕ → ℝ) (j : ℕ) :
    topWire c (j+1) = operandTop c j 0 * operandTop c j 1 := by
  unfold topWire
  simp only [wire,ite_true]
  rw [show weights c (2*j) = row (c (2*j)) from rfl, show weights c (2*j+1) = row (c (2*j+1)) from rfl]
  rw [pow_succ,show (2:ℕ)^j * 2 = 2^j+2^j by omega,
      coeff_mul_add_eq_of_natDegree_le
        (line_degree_cap j _ _ _ (wire_degree_caps c j).1)
        (line_degree_cap j _ _ _ (wire_degree_caps c j).1)]
  rw [line_top,line_top]
  simp [operandTop]

theorem readout_top (c : ℕ → ℕ → ℝ) (m : ℕ) :
    (readout X (weights c) m).coeff (2^m) = c (2*m) (m+1) * topWire c m :=
  line_top c m (c (2*m))

/-- Full degree forces all intermediate operands to attain their maximal cap,
rather than extrapolating only from the final degree. -/
theorem earlier_top_nonzero (c : ℕ → ℕ → ℝ) (m : ℕ)
    (hm : topWire c m ≠ 0) :
    (∀ j ≤ m, topWire c j ≠ 0) ∧ (∀ j < m, operandTop c j 0 ≠ 0 ∧ operandTop c j 1 ≠ 0) := by
  induction m with
  | zero =>
    constructor
    · intro j hj
      have h : j=0 := by omega
      rw [h]
      exact hm
    · intro j hj
      omega
  | succ m ih =>
    rw [topWire_succ] at hm
    have hL := left_ne_zero_of_mul hm
    have hR := right_ne_zero_of_mul hm
    have hprev : topWire c m ≠ 0 := right_ne_zero_of_mul hL
    obtain ⟨h1,h2⟩ := ih hprev
    refine ⟨fun j hj => ?_,fun j hj => ?_⟩
    · by_cases he : j=m+1
      · simpa [he,topWire_succ] using hm
      · exact h1 j (by omega)
    · by_cases he : j=m
      · simpa [he] using And.intro hL hR
      · exact h2 j (by omega)

theorem fullDegree_forces_gates {m : ℕ} {z : RawWeights m} (hz : z ∈ fullDegree m) :
    let c := slots m z
    (c (2*m) (m+1) ≠ 0) ∧ (∀ j ≤ m, topWire c j ≠ 0) ∧
      (∀ j < m, operandTop c j 0 ≠ 0 ∧ operandTop c j 1 ≠ 0) := by
  dsimp
  change (rawPoly m z).coeff (2^m) ≠ 0 at hz
  rw [rawPoly,readout_top] at hz
  obtain ⟨h1,h2⟩ := earlier_top_nonzero (slots m z) m (right_ne_zero_of_mul hz)
  exact ⟨left_ne_zero_of_mul hz,h1,h2⟩

/-- Each operand can be normalized to a truly monic polynomial, without
assuming a regular flag or skipping lower coefficients. -/
def normalizedOperand (c : ℕ → ℕ → ℝ) (j b : ℕ) : Poly :=
  C (operandTop c j b)⁻¹ * line j (wire X (weights c) j) (weights c (2*j+b))

theorem normalizedOperand_coeff (c : ℕ → ℕ → ℝ) (j b : ℕ) (h : operandTop c j b ≠ 0) :
    (normalizedOperand c j b).coeff (2^j) = 1 := by
  unfold normalizedOperand
  rw [coeff_C_mul,show weights c (2*j+b) = row (c (2*j+b)) from rfl,line_top]
  exact inv_mul_cancel₀ h

theorem normalizedOperand_monic_degree (c : ℕ → ℕ → ℝ) (j b : ℕ) (h : operandTop c j b ≠ 0) :
    (normalizedOperand c j b).Monic ∧ (normalizedOperand c j b).natDegree = 2^j := by
  have hc := normalizedOperand_coeff c j b h
  have hd : (normalizedOperand c j b).natDegree ≤ 2^j :=
    (natDegree_C_mul_le _ _).trans (line_degree_cap j _ _ _ (wire_degree_caps c j).1)
  have hdl : 2^j ≤ (normalizedOperand c j b).natDegree := le_natDegree_of_ne_zero (by rw [hc]; norm_num)
  have he := le_antisymm hd hdl
  exact ⟨by unfold Monic; rw [←coeff_natDegree,he,hc],he⟩

end
end MF01.General
