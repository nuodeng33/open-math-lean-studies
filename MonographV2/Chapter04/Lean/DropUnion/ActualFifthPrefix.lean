module
public import DropUnion.PivotPrefixRecovery
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section

/-- The degree-at-most-31 intersection is the first seven columns, for any actual
basis whose first seven have zero degree-32 coefficient and last is monic. -/
theorem first7_span_iff_last_zero {P : Mat33} {G : Fin 8 → E32}
    (hspan : Submodule.span ℝ (Set.range G)=subspaceOfProj P)
    (hzero : ∀ i:Fin 8, i.val<7 → G i (Fin.last 32)=0)
    (hlast : G 7 (Fin.last 32)=1) (x : E32) :
    x∈firstBasisSpan8 G 7 ↔ x∈subspaceOfProj P ∧ x (Fin.last 32)=0 := by
  constructor
  · intro hx
    let Z : Submodule ℝ E32 := subspaceOfProj P ⊓ LinearMap.ker (LinearMap.proj (Fin.last 32))
    have hle : firstBasisSpan8 G 7≤Z := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i,hi,rfl⟩
      refine ⟨?_,?_⟩
      · rw [←hspan]; exact Submodule.subset_span ⟨i,rfl⟩
      · change G i (Fin.last 32)=0; exact hzero i hi
    exact hle hx
  · rintro ⟨hx,hxz⟩
    rw [←hspan] at hx
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hx
    have hl := congrFun hc (Fin.last 32)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hxz] at hl
    rw [Finset.sum_eq_single (7:Fin 8)] at hl
    · rw [hlast,mul_one] at hl
      rw [←hc]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : i.val<7
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,hi,rfl⟩)
      · have he : i=7 := Fin.ext (by omega)
        subst i
        rw [hl,zero_smul]
        exact Submodule.zero_mem _
    · intro i _ hi
      rw [hzero i (by
        have hh : i.val≠7 := fun h=>hi (Fin.ext h)
        omega),mul_zero]
    · simp

lemma shapePiv_last (s : Rank32.Shape) : shapePiv8 s 7=Fin.last 32 := by
  apply Fin.ext
  cases s <;> rfl

lemma normProj25_span_basis (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    Submodule.span ℝ (Set.range (normBasis25 s u))=subspaceOfProj (normProj25 s u) :=
  ((eq_projOfFrame_gramSchmidt8_of_fixes (normProj25_frame_fixes s u).1
    (linearIndependent_normBasis25 s u) (normProj25_frame_fixes s u).2).1).symm

lemma normBasis25_zero32 (s : Rank32.Shape) (u : Fin 25 → ℝ) (i : Fin 8) (hi : i.val<7) :
    normBasis25 s u i (Fin.last 32)=0 := by
  change (normPolyBasis25 s u i).coeff 32=0
  apply (normPolyBasis25_triangular s u i).1
  have hi7 : i<7 := hi
  have h := (wirePolyBasis35_triangular s 0).1 hi7
  cases s <;> exact h

lemma normBasis25_last32 (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normBasis25 s u 7 (Fin.last 32)=1 := by
  cases s <;> exact (normPolyBasis25_triangular _ u 7).2

/-- Across all three original dominant histories, the first seven generators are exactly
recovered in the chart of any chosen center. In contrast to first6 recovery, the fifth
pivot is allowed to be higher than the center's pivot. -/
theorem actual_fifth_prefix_recovery (s t : Rank32.Shape) (u : Fin 25 → ℝ)
    (hd : (pivotBlock8 (shapePiv8 s) (normProj25 t u)).det≠0) :
    firstBasisSpan8 (normBasis25 t u) 7 =
      firstBasisSpan8 (pivotReadBasis8 (shapePiv8 s) (normProj25 t u)) 7 := by
  let P := normProj25 t u
  have hP := (normProj25_frame_fixes t u).1
  let B := pivotReadBasis8 (shapePiv8 s) P
  have hB0 : ∀ i:Fin 8,i.val<7 → B i (Fin.last 32)=0 := by
    intro i hi
    dsimp only [B,P]
    rw [←shapePiv_last s,pivotReadBasis8_coords _ hd]
    simp [show (7:Fin 8)≠i by intro hh; rw [←hh] at hi; omega]
  have hB1 : B 7 (Fin.last 32)=1 := by
    dsimp only [B,P]
    rw [←shapePiv_last s,pivotReadBasis8_coords _ hd]; simp
  ext x
  rw [first7_span_iff_last_zero (normProj25_span_basis t u)
    (normBasis25_zero32 t u) (normBasis25_last32 t u),
    first7_span_iff_last_zero (pivotReadBasis8_span _ hP hd) hB0 hB1]

/-- If a higher-history fifth vector is read in a lower center's pivot chart, its
true higher leading coefficient cannot vanish: lower pivot row d₆ remains one. -/
theorem actual_high_fifth_coeff_nonzero (s t : Rank32.Shape) (u : Fin 25 → ℝ)
    (hd : (pivotBlock8 (shapePiv8 s) (normProj25 t u)).det≠0) :
    pivotReadBasis8 (shapePiv8 s) (normProj25 t u) 6 (shapePiv8 t 6)≠0 := by
  let P := normProj25 t u
  let B := pivotReadBasis8 (shapePiv8 s) P
  let G := normBasis25 t u
  have hBmem : B 6∈firstBasisSpan8 G 7 := by
    rw [actual_fifth_prefix_recovery s t u hd]
    exact Submodule.subset_span ⟨6,by decide,rfl⟩
  have hgmem : B 6 ∈ Submodule.span ℝ (Set.range G) := by
    apply (show firstBasisSpan8 G 7≤Submodule.span ℝ (Set.range G) from Submodule.span_mono ?_) hBmem
    rintro _ ⟨j,_,rfl⟩; exact ⟨j,rfl⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hgmem
  have hB32 : B 6 (Fin.last 32)=0 := by
    dsimp only [B,P]
    rw [←shapePiv_last s,pivotReadBasis8_coords _ hd]; norm_num
  have hlast : c 7=0 := by
    have hh := congrFun hc (Fin.last 32)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hB32] at hh
    rw [Finset.sum_eq_single (7:Fin 8)] at hh
    · change c 7*normBasis25 t u 7 (Fin.last 32)=0 at hh
      rw [normBasis25_last32 t u,mul_one] at hh
      exact hh
    · intro j _ hj
      change c j*normBasis25 t u j (Fin.last 32)=0
      rw [normBasis25_zero32 t u j (by
        have hz : j.val≠7 := fun h=>hj (Fin.ext h); omega),mul_zero]
    · simp
  by_contra hz
  have h6 : c 6=0 := by
    have hh := congrFun hc (shapePiv8 t 6)
    change (∑ i : Fin 8,c i • G i) (shapePiv8 t 6)=B 6 (shapePiv8 t 6) at hh
    change B 6 (shapePiv8 t 6)=0 at hz
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hz] at hh
    rw [Finset.sum_eq_single (6:Fin 8)] at hh
    · change c 6*(normPolyBasis25 t u 6).coeff (wirePivotDeg t 6)=0 at hh
      rw [(normPolyBasis25_triangular t u 6).2,mul_one] at hh
      exact hh
    · intro j _ hj
      by_cases h : j=7
      · subst j; rw [hlast,zero_mul]
      · have hj6 : j < 6 := by
          have hn : j.val≠7 := fun e=>h (Fin.ext e)
          have hn' : j.val≠6 := fun e=>hj (Fin.ext e)
          omega
        change c j*(normPolyBasis25 t u j).coeff (wirePivotDeg t 6)=0
        rw [(normPolyBasis25_triangular t u j).1 _ ((wirePolyBasis35_triangular t 0).1 hj6),mul_zero]
    · simp
  have hcontra := congrFun hc (shapePiv8 s 6)
  change (∑ i : Fin 8,c i • G i) (shapePiv8 s 6)=B 6 (shapePiv8 s 6) at hcontra
  have hb6 : B 6 (shapePiv8 s 6)=1 := by
    dsimp only [B,P]
    rw [pivotReadBasis8_coords _ hd]; simp
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,hb6] at hcontra
  have hsum0 : ∑ i : Fin 8, c i*G i (shapePiv8 s 6)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi7 : i=7
    · subst i; rw [hlast,zero_mul]
    by_cases hi6 : i=6
    · subst i; rw [h6,zero_mul]
    have hlt : i < 6 := by
      have hn : i.val≠7 := fun h=>hi7 (Fin.ext h)
      have hn' : i.val≠6 := fun h=>hi6 (Fin.ext h)
      omega
    change c i*(normPolyBasis25 t u i).coeff (wirePivotDeg s 6)=0
    rw [(normPolyBasis25_triangular t u i).1 _ (shapePiv_common6_lt s t i 6 hlt hlt),mul_zero]
  rw [hsum0] at hcontra
  norm_num at hcontra

#print axioms actual_fifth_prefix_recovery
#print axioms actual_high_fifth_coeff_nonzero
end
end MultiplicationBudget.DropUnion
