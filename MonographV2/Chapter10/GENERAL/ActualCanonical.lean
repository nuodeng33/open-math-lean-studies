import RawCanonicalBasis
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def rawRegister {m : ℕ} (z : NormalizedSource m) (a : ℝ) (j : ℕ) : Poly :=
  if j≤m then
    (wire X (weights (slots m z.val)) j (j+1)).comp (X+C (-a))
  else X^(2^j)

lemma rawRegister_degree_monic {m : ℕ} (z : NormalizedSource m) (a : ℝ) (j : ℕ) :
    (rawRegister z a j).natDegree=2^j ∧ (rawRegister z a j).Monic := by
  unfold rawRegister
  split
  · rename_i hj
    let W := wire X (weights (slots m z.val)) j (j+1)
    have hb : W.natDegree≤2^j := (wire_degree_caps _ j).1 _ (by omega)
    have htop : W.coeff (2^j)=1 := normalized_topWire z j hj
    have hd : W.natDegree=2^j := le_antisymm hb (le_natDegree_of_ne_zero (by rw [htop]; norm_num))
    have hm : W.Monic := by
      unfold Monic
      rw [leadingCoeff,hd,htop]
    change (W.comp (X+C (-a))).natDegree=2^j ∧ (W.comp (X+C (-a))).Monic
    exact ⟨by rw [natDegree_comp,hd,natDegree_X_add_C,mul_one],
      hm.comp (monic_X_add_C _) (by rw [natDegree_X_add_C]; decide)⟩
  · simp

abbrev actualCanonical {m : ℕ} (z : NormalizedSource m) (a : ℝ) (j : ℕ) : Poly :=
  canonicalizeRegisters (rawRegister z a) j

theorem actualCanonical_degree_monic {m : ℕ} (z:NormalizedSource m) (a:ℝ) (j:ℕ) :
    (actualCanonical z a j).natDegree=2^j ∧ (actualCanonical z a j).Monic :=
  canonicalizeRegisters_degree _ (fun i => (rawRegister_degree_monic z a i).1)
    (fun i => (rawRegister_degree_monic z a i).2) j

theorem actualCanonical_pivot {m : ℕ} (z:NormalizedSource m) (a:ℝ) (j l:ℕ) :
    (actualCanonical z a j).coeff (2^l) = if l=j then 1 else 0 :=
  canonicalizeRegisters_pivot _ (fun i => (rawRegister_degree_monic z a i).1)
    (fun i => (rawRegister_degree_monic z a i).2) j l

theorem actualCanonical_constant {m : ℕ} (z:NormalizedSource m) (a:ℝ) (j:ℕ) :
    (actualCanonical z a j).coeff 0=0 :=
  canonicalizeRegisters_constant _ j

theorem actualCanonical_zero {m : ℕ} (z : NormalizedSource m) (a : ℝ) :
    actualCanonical z a 0 = X := by
  unfold actualCanonical
  rw [canonicalizeRegisters]
  simp [rawRegister,wire]

lemma canonical_degree_one {p:Poly} (hd:p.natDegree=2) (hm:p.Monic)
    (h0:p.coeff 0=0) (h1:p.coeff 1=0) : p=X^2 := by
  ext n
  by_cases h : n>2
  · simp [coeff_eq_zero_of_natDegree_lt (hd.symm ▸ h),coeff_X_pow,show n≠2 by omega]
  · interval_cases n
    · simpa using h0
    · simpa using h1
    · rw [←hd,hm.coeff_natDegree]
      simp [coeff_X_pow,hd]

theorem actualCanonical_one {m : ℕ} (z : NormalizedSource m) (a : ℝ) :
    actualCanonical z a 1 = X^2 := by
  refine canonical_degree_one (actualCanonical_degree_monic z a 1).1
    (actualCanonical_degree_monic z a 1).2 (actualCanonical_constant z a 1) ?_
  simpa using actualCanonical_pivot z a 1 0

end
end MF01.General
