module
public import DropUnion.ActualPivotRecovery
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

def firstBasisSpan8 (G : Fin 8 → E32) (r : ℕ) : Submodule ℝ E32 :=
    Submodule.span ℝ {x | ∃ i : Fin 8,i.val < r ∧ x=G i}

/-- Triangular prefix reconstruction needs no assumptions on the later columns.
In particular a competing higher fifth pivot can use the lower center's pivot chart. -/
theorem pivot_prefix_span_recovered (d : Fin 8 → Fin 33) {P : Mat33}
    (hP : P∈Gr8) (hd : (pivotBlock8 d P).det≠0)
    (G : Fin 8 → E32) (r : ℕ)
    (hfix : ∀ j : Fin 8, j.val < r → matVec33 P (G j)=G j)
    (hdiag : ∀ j : Fin 8, j.val < r → G j (d j)=1)
    (htri : ∀ j i : Fin 8, j.val < r → j < i → G j (d i)=0) :
    firstBasisSpan8 G r=firstBasisSpan8 (pivotReadBasis8 d P) r := by
  let B := pivotReadBasis8 d P
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨j,hj,rfl⟩
    rw [pivotReadBasis8_reconstruct d hP hd (hfix j hj)]
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val < r
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
    · have hji : j < i := by omega
      rw [htri j i hj hji,zero_smul]
      exact Submodule.zero_mem _
  · apply Submodule.span_le.mpr
    have hBmem : ∀ n : ℕ, ∀ i : Fin 8,i.val=n → n < r → B i∈firstBasisSpan8 G r := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro i hin hr
        have hir : i.val < r := hin.trans_lt hr
        have hGmem : G i∈firstBasisSpan8 G r := Submodule.subset_span ⟨i,hir,rfl⟩
        have hrecon := pivotReadBasis8_reconstruct d hP hd (hfix i hir)
        change G i=∑ k : Fin 8,G i (d k) • B k at hrecon
        have hrest : ∑ k ∈ Finset.univ.erase i,G i (d k) • B k∈firstBasisSpan8 G r := by
          apply Submodule.sum_mem
          intro k hk
          have hki : k≠i := (Finset.mem_erase.mp hk).1
          rcases lt_trichotomy k i with hlt|heq|hgt
          · exact Submodule.smul_mem _ _ (ih k.val (by omega) k rfl (by omega))
          · exact (hki heq).elim
          · rw [htri i k hir hgt,zero_smul]
            exact Submodule.zero_mem _
        have heq : B i=G i-∑ k ∈ Finset.univ.erase i,G i (d k) • B k := by
          rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hdiag i hir,one_smul] at hrecon
          calc
            B i = (∑ k ∈ Finset.univ.erase i,G i (d k) • B k)+B i-
                (∑ k ∈ Finset.univ.erase i,G i (d k) • B k) := by abel
            _ = _ := congrArg (fun x => x-(∑ k ∈ Finset.univ.erase i,G i (d k) • B k)) hrecon.symm
        rw [heq]
        exact Submodule.sub_mem _ hGmem hrest
    rintro x ⟨i,hi,rfl⟩
    exact hBmem i.val i rfl hi

lemma shapePiv_common6 (s t : Rank32.Shape) (i : Fin 8) (hi : i.val < 6) :
    wirePivotDeg s i=wirePivotDeg t i := by
  cases s <;> cases t <;> fin_cases i <;> simp_all [wirePivotDeg]

lemma shapePiv_common6_lt (s t : Rank32.Shape) (i j : Fin 8) (hi : i.val < 6) (hij : i < j) :
    wirePivotDeg t i<wirePivotDeg s j := by
  rw [←shapePiv_common6 s t i hi]
  exact (wirePolyBasis35_triangular s 0).1 hij

/-- Across all three true history shapes, any common real projector chart recovers
the physical first 5 or 6 generator span (the degree-8 or degree-12 prefix)
independently of which history supplied the actual projector. -/
theorem actual_common_prefix_recovery (s t : Rank32.Shape) (u : Fin 25 → ℝ) {r : ℕ} (hr : r≤6)
    (hd : (pivotBlock8 (shapePiv8 s) (normProj25 t u)).det≠0) :
    firstBasisSpan8 (normBasis25 t u) r =
      firstBasisSpan8 (pivotReadBasis8 (shapePiv8 s) (normProj25 t u)) r := by
  apply pivot_prefix_span_recovered _ (normProj25_frame_fixes t u).1 hd
  · exact fun j _ => (normProj25_frame_fixes t u).2 j
  · intro j hj
    change (normPolyBasis25 t u j).coeff (wirePivotDeg s j)=1
    rw [shapePiv_common6 s t j (by omega)]
    exact (normPolyBasis25_triangular t u j).2
  · intro j i hj hji
    change (normPolyBasis25 t u j).coeff (wirePivotDeg s i)=0
    exact (normPolyBasis25_triangular t u j).1 _ (shapePiv_common6_lt s t j i (by omega) hji)

#print axioms pivot_prefix_span_recovered
#print axioms actual_common_prefix_recovery
end
end MultiplicationBudget.DropUnion
