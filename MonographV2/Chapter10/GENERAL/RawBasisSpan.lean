import ActualCanonical
open Set Polynomial SignBudget
namespace MF01.General
noncomputable section

def registerSpan (B:ℕ→Poly) (j:ℕ) : Submodule ℝ Poly :=
  Submodule.span ℝ (insert 1 (B '' Iic j))

lemma registerSpan_one (B:ℕ→Poly) (j:ℕ) : (1:Poly) ∈ registerSpan B j :=
  Submodule.subset_span (mem_insert _ _)

lemma registerSpan_C (B:ℕ→Poly) (j:ℕ) (c:ℝ) : C c ∈ registerSpan B j := by
  simpa [smul_eq_C_mul] using (registerSpan B j).smul_mem c (registerSpan_one B j)

lemma registerSpan_register (B:ℕ→Poly) {i j:ℕ} (h:i≤j) : B i∈registerSpan B j :=
  Submodule.subset_span (mem_insert_of_mem _ ⟨i,h,rfl⟩)

lemma registerSpan_mono (B:ℕ→Poly) {i j:ℕ} (h:i≤j) : registerSpan B i ≤ registerSpan B j :=
  Submodule.span_mono (by
    intro x hx
    rcases mem_insert_iff.mp hx with rfl|⟨k,hk,rfl⟩
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ ⟨k,hk.trans h,rfl⟩)

theorem canonicalizeRegisters_mem_span (B:ℕ→Poly) (j:ℕ) :
    canonicalizeRegisters B j ∈ registerSpan B j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [canonicalizeRegisters]
    apply Submodule.sub_mem _ (Submodule.sub_mem _ (registerSpan_register B le_rfl) (registerSpan_C B j _))
    apply Submodule.sum_mem
    intro i _
    rw [←smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (registerSpan_mono B i.isLt.le (ih i i.isLt))

theorem register_mem_canonical_span (B:ℕ→Poly) (j:ℕ) :
    B j ∈ registerSpan (canonicalizeRegisters B) j := by
  rw [register_reconstruction B j]
  apply Submodule.add_mem _ (Submodule.add_mem _ (registerSpan_register _ le_rfl) (registerSpan_C _ j _))
  apply Submodule.sum_mem
  intro i _
  rw [←smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (registerSpan_register _ i.isLt.le)

theorem registerSpan_canonical_eq (B:ℕ→Poly) (j:ℕ) :
    registerSpan (canonicalizeRegisters B) j = registerSpan B j := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    rcases mem_insert_iff.mp hx with rfl|⟨i,hi,rfl⟩
    · exact registerSpan_one _ _
    · exact registerSpan_mono B hi (canonicalizeRegisters_mem_span B i)
  · apply Submodule.span_le.mpr
    intro x hx
    rcases mem_insert_iff.mp hx with rfl|⟨i,hi,rfl⟩
    · exact registerSpan_one _ _
    · exact registerSpan_mono _ hi (register_mem_canonical_span B i)

/-- Coordinates extracted at the constant and dyadic pivots give back all
polynomials in the previous register span. -/
def canonicalExpand (B:ℕ→Poly) (j:ℕ) (W:Poly) : Poly :=
  C (W.coeff 0)+∑ i:Fin (j+1), C (W.coeff (2^i.val))*canonicalizeRegisters B i

lemma canonicalExpand_add (B:ℕ→Poly) (j:ℕ) (x y:Poly) :
    canonicalExpand B j (x+y) = canonicalExpand B j x + canonicalExpand B j y := by
  simp only [canonicalExpand,coeff_add,map_add,add_mul,Finset.sum_add_distrib]
  abel

lemma canonicalExpand_smul (B:ℕ→Poly) (j:ℕ) (a:ℝ) (x:Poly) :
    canonicalExpand B j (a • x) = a • canonicalExpand B j x := by
  simp only [canonicalExpand,smul_eq_C_mul,coeff_C_mul,map_mul,mul_assoc,Finset.mul_sum,mul_add]

theorem canonicalExpand_eq (B:ℕ→Poly) (hd:∀ j,(B j).natDegree=2^j)
    (hm:∀j,(B j).Monic) (j:ℕ) (W:Poly) (hW:W∈registerSpan B j) :
    canonicalExpand B j W = W := by
  rw [←registerSpan_canonical_eq] at hW
  induction hW using Submodule.span_induction with
  | mem x hx =>
    rcases mem_insert_iff.mp hx with rfl|⟨i,hi,rfl⟩
    · simp [canonicalExpand,coeff_one]
    · unfold canonicalExpand
      rw [canonicalizeRegisters_constant,map_zero,zero_add]
      let q : Fin (j+1) := ⟨i,by exact Nat.lt_succ_of_le hi⟩
      rw [Finset.sum_eq_single q]
      · rw [canonicalizeRegisters_pivot B hd hm]
        simp [q]
      · intro k _ hk
        rw [canonicalizeRegisters_pivot B hd hm]
        have hn : k.val≠i := fun h => hk (Fin.ext h)
        simp [hn]
      · simp
  | zero => simp [canonicalExpand]
  | add x y hx hy ihx ihy =>
    rw [canonicalExpand_add,ihx,ihy]
  | smul a x hx ih =>
    rw [canonicalExpand_smul,ih]

end
end MF01.General
