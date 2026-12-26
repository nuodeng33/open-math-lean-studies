import RawBasisSpan
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

lemma wire_predecessor (c:ℕ→ℕ→Poly) (i j:ℕ) (h:i≤j) :
    wire X c j (i+1) = wire X c i (i+1) := by
  induction j with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ j ih =>
    by_cases hi:i=j+1
    · subst i; rfl
    · rw [wire]
      simp only [show i+1≠j+2 by omega,ite_false]
      exact ih (by omega)

lemma wire_const (c:ℕ→ℕ→Poly) (j:ℕ) : wire X c j 0=1 := by
  induction j with
  | zero => simp [wire]
  | succ j ih => simpa [wire] using ih

lemma shifted_wire_span {m : ℕ} (z:NormalizedSource m) (a:ℝ) (j:ℕ) (hj:j≤m)
    (i:ℕ) (hi:i<j+2) :
    (wire X (weights (slots m z.val)) j i).comp (X+C (-a)) ∈ registerSpan (rawRegister z a) j := by
  cases i with
  | zero => rw [wire_const,one_comp]; exact registerSpan_one _ _
  | succ i =>
    have hij : i≤j := by omega
    rw [wire_predecessor _ _ _ hij]
    change _ ∈ registerSpan (rawRegister z a) j
    have he : rawRegister z a i = (wire X (weights (slots m z.val)) i (i+1)).comp (X+C (-a)) := by
      simp [rawRegister,hij.trans hj]
    rw [←he]
    exact registerSpan_register _ hij

def shiftedLine {m:ℕ} (z:NormalizedSource m) (a:ℝ) (j r:ℕ) : Poly :=
  (line j (wire X (weights (slots m z.val)) j) (weights (slots m z.val) r)).comp (X+C (-a))

theorem shiftedLine_span {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j:ℕ} (hj:j≤m) (r:ℕ) :
    shiftedLine z a j r ∈ registerSpan (rawRegister z a) j := by
  unfold shiftedLine line
  rw [sum_comp]
  apply Submodule.sum_mem
  intro i hi
  rw [show weights (slots m z.val) r i = C (slots m z.val r i) from rfl,C_mul_comp,←smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (shifted_wire_span z a j hj i (Finset.mem_range.mp hi))

theorem shiftedLine_expand {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j:ℕ} (hj:j≤m) (r:ℕ) :
    shiftedLine z a j r =
      C ((shiftedLine z a j r).coeff 0)+
        ∑ i:Fin (j+1), C ((shiftedLine z a j r).coeff (2^i.val))*actualCanonical z a i :=
  (canonicalExpand_eq _ (fun i => (rawRegister_degree_monic z a i).1)
    (fun i => (rawRegister_degree_monic z a i).2) j _ (shiftedLine_span z a hj r)).symm

lemma shifted_topCoeff (p:Poly) (n:ℕ) (h:p.natDegree≤n) (a:ℝ) :
    (p.comp (X+C (-a))).coeff n=p.coeff n := by
  have hc : (p.comp (X+C (-a))).natDegree=p.natDegree := by rw [natDegree_comp,natDegree_X_add_C,mul_one]
  by_cases he:p.natDegree=n
  · rw [←he,←hc,coeff_natDegree,hc,coeff_natDegree]
    change (p.comp (X+C (-a))).leadingCoeff = p.leadingCoeff
    rw [leadingCoeff_comp (by rw [natDegree_X_add_C]; decide)]
    rw [show (X+C (-a):Poly).leadingCoeff=1 from monic_X_add_C (-a),one_pow,mul_one]
  · have hz := lt_of_le_of_ne h he
    rw [coeff_eq_zero_of_natDegree_lt (hc ▸ hz),coeff_eq_zero_of_natDegree_lt hz]

theorem shiftedOperand_top {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j b:ℕ}
    (hj:j<m) (hb:b<2) : (shiftedLine z a j (2*j+b)).coeff (2^j)=1 := by
  unfold shiftedLine
  change ((line j (wire X (weights (slots m z.val)) j) (row (slots m z.val (2*j+b)))).comp (X+C (-a))).coeff (2^j)=1
  rw [shifted_topCoeff _ _ (line_degree_cap j _ _ _ (wire_degree_caps _ j).1),line_top,
    normalized_pivots z hj hb,normalized_topWire z j hj.le,mul_one]

/-- Every actual normalized operand in the centered canonical coordinates
has its canonical top term plus the lower terms reconstructed from dyadic
pivots, with all coefficients obtained from the original padded raw wire. -/
theorem shiftedOperand_expand {m:ℕ} (z:NormalizedSource m) (a:ℝ) {j b:ℕ}
    (hj:j<m) (hb:b<2) :
    shiftedLine z a j (2*j+b) = actualCanonical z a j +
      C ((shiftedLine z a j (2*j+b)).coeff 0)+
      ∑ i:Fin j,C ((shiftedLine z a j (2*j+b)).coeff (2^i.val))*actualCanonical z a i := by
  conv_lhs => rw [shiftedLine_expand z a hj.le (2*j+b)]
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,shiftedOperand_top z a hj hb,map_one,one_mul]
  abel

end
end MF01.General
