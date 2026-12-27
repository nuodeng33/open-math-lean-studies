module
public import Ch4Geom.M006
public import DropUnion.PivotPrefixRecovery

-- Source DropUnion.BCanonicalPrefixRecovery
section PhysicalPart1
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def bCanonicalBasis (P : Mat33) : Fin 8→E32 := pivotReadBasis8 (shapePiv8 .product20) P

/-- Eliminate one pivot before specializing the frame entries. -/
lemma monic_row_lower_diff (G B : Fin 8 → E32) (d : Fin 8 → Fin 33) (i : Fin 8)
    (he : firstBasisSpan8 G i.val = firstBasisSpan8 B i.val)
    (hr : G i = ∑ j, G i (d j) • B j)
    (hdiag : G i (d i) = 1) (hh : ∀ j, i < j → G i (d j) = 0) :
    G i - B i ∈ firstBasisSpan8 G i.val := by
  rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i),hdiag,one_smul] at hr
  rw [he,hr,add_sub_cancel_right]
  apply Submodule.sum_mem
  intro j hj
  by_cases lt : j < i
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j,lt,rfl⟩)
  have gt : i < j := lt_of_le_of_ne (le_of_not_gt lt) (Ne.symm (Finset.mem_erase.mp hj).1)
  rw [hh _ gt,zero_smul]
  exact Submodule.zero_mem _

/-- Common recovery through the sixth row, as well as a seventh row
whenever the source and target use the same pivot there. -/
lemma common_pivot_lower (s t : Rank32.Shape) (u : Fin 25 → ℝ)
    (i : Fin 8) (hi : i.val ≤ 6) (hd : wirePivotDeg s i = wirePivotDeg t i)
    (h : (pivotBlock8 (shapePiv8 s) (normProj25 t u)).det ≠ 0) :
    normBasis25 t u i - pivotReadBasis8 (shapePiv8 s) (normProj25 t u) i ∈
      firstBasisSpan8 (normBasis25 t u) i.val := by
  have hdiag : normBasis25 t u i (shapePiv8 s i) = 1 := by
    change (normPolyBasis25 t u i).coeff (wirePivotDeg s i) = 1
    rw [hd]
    exact (normPolyBasis25_triangular t u i).2
  have hu (j : Fin 8) (hj : i < j) : normBasis25 t u i (shapePiv8 s j) = 0 := by
    have hlt : wirePivotDeg t i < wirePivotDeg s j := hd ▸ (wirePolyBasis35_triangular s 0).1 hj
    exact (normPolyBasis25_triangular t u i).1 _ hlt
  exact monic_row_lower_diff _ _ (shapePiv8 s) i (actual_common_prefix_recovery s t u hi h)
    (pivotReadBasis8_reconstruct _ (normProj25_frame_fixes t u).1 h
      ((normProj25_frame_fixes t u).2 i)) hdiag hu

lemma bCanonical_lower_diff (u : Fin 25→ℝ) (i : Fin 8) (hi : i.val ≤ 6) :
    normBasis25 .product20 u i-bCanonicalBasis (normProj25 .product20 u) i ∈
      firstBasisSpan8 (normBasis25 .product20 u) i.val := by
  exact common_pivot_lower .product20 .product20 u i hi rfl (actual_norm_pivot_det .product20 u)

lemma vecPoly32_mem_prefix {u : Fin 25→ℝ} {r : ℕ} {x : E32}
    (hx : x∈firstBasisSpan8 (normBasis25 .product20 u) r) : vecPoly32 x∈normPrefixSpan .product20 u r := by
  unfold firstBasisSpan8 at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,rfl⟩ := hx
    change vecPoly32 (polyToE32 (nb u i))∈normPrefixSpan .product20 u r
    rw [vecPoly32_polyToE32 (hasCap_mono ((wirePolyBasis35_triangular .product20 0).2.1 i) (normPolyBasis25_triangular .product20 u i).1)]
    exact bPrefix_basis_mem u r i hi
  | zero =>
    have h : vecPoly32 (0:E32)=0 := by unfold vecPoly32; simp
    rw [h]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [vecPoly32_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [vecPoly32_smul]; exact Submodule.smul_mem _ _ hx

lemma vecPoly32_sub (x y : E32) : vecPoly32 (x-y)=vecPoly32 x-vecPoly32 y := by
  rw [sub_eq_add_neg,sub_eq_add_neg,vecPoly32_add]
  have h : vecPoly32 (-y)=-vecPoly32 y := by
    calc
      vecPoly32 (-y)=vecPoly32 ((-1:ℝ) • y) := by simp
      _=(-1:ℝ) • vecPoly32 y := vecPoly32_smul _ _
      _=-vecPoly32 y := by simp
  rw [h]

lemma common_pivot_poly (u : Fin 25→ℝ) (i : Fin 8) {v : E32}
    (h : normBasis25 .product20 u i - v ∈ firstBasisSpan8 (normBasis25 .product20 u) i.val) :
    nb u i - vecPoly32 v ∈ normPrefixSpan .product20 u i.val := by
  have he := vecPoly32_mem_prefix h
  rw [vecPoly32_sub] at he
  change vecPoly32 (polyToE32 (nb u i)) - vecPoly32 v ∈ _ at he
  rwa [vecPoly32_polyToE32 (hasCap_mono ((wirePolyBasis35_triangular .product20 0).2.1 i)
    (normPolyBasis25_triangular .product20 u i).1)] at he

lemma bCanonical_poly_lower_diff (u : Fin 25→ℝ) (i : Fin 8) (hi : i.val ≤ 6) :
    nb u i-vecPoly32 (bCanonicalBasis (normProj25 .product20 u) i)∈normPrefixSpan .product20 u i.val := by
  exact common_pivot_poly u i (bCanonical_lower_diff u i hi)

/-- Exact continuous center obtained from the recovered quartic row of the actual projector. -/
def bProjectorCenter (P : Mat33) : ℝ := -bCanonicalBasis P 3 3 / 4

def bProjectorH (P : Mat33) : E32 := shiftVec32 (bProjectorCenter P) (bCanonicalBasis P 4)
def bProjectorT (P : Mat33) : E32 := shiftVec32 (bProjectorCenter P) (bCanonicalBasis P 5)

def bProjectorPrefixCoords (P : Mat33) : Fin 8→ℝ :=
  let H := bProjectorH P
  let T := bProjectorT P
  ![H 6,H 5,H 3,T 10,T 9,T 6-T 8*H 6,T 5-T 8*H 5,T 3-T 8*H 3]

theorem bCanonicalBasis_continuousAt {P : Mat33} (h : (pivotBlock8 (shapePiv8 .product20) P).det≠0) :
    ContinuousAt bCanonicalBasis P := pivotReadBasis8_continuousAt _ h

theorem bProjectorCenter_continuousAt {P : Mat33} (h : (pivotBlock8 (shapePiv8 .product20) P).det≠0) :
    ContinuousAt bProjectorCenter P := by
  have step : ∀ f : Mat33 → Fin 8 → E32, ContinuousAt f P →
      ContinuousAt (fun Q : Mat33 => -(f Q 3 3) / 4) P := by
    intro f hf
    have row : ContinuousAt (fun Q : Mat33 => f Q 3) P :=
      (continuous_apply (3 : Fin 8)).continuousAt.comp hf
    have slot : ContinuousAt (fun Q : Mat33 => f Q 3 3) P :=
      (continuous_apply (3 : Fin 33)).continuousAt.comp row
    exact slot.neg.div_const 4
  exact step bCanonicalBasis (bCanonicalBasis_continuousAt h)

lemma bShift_continuousAt {A : Type*} [TopologicalSpace A] {P : A} (f : A→ℝ) (g : A→E32)
    (hf : ContinuousAt f P) (hg : ContinuousAt g P) :
    ContinuousAt (fun Q=>shiftVec32 (f Q) (g Q)) P := by
  change ContinuousAt ((fun z : ℝ×E32=>shiftVec32 z.1 z.2) ∘ (fun Q : A=>(f Q,g Q))) P
  have hpair : ContinuousAt (fun Q : A=>(f Q,g Q)) P := hf.prodMk hg
  have hshift : ContinuousAt (fun z : ℝ×E32=>shiftVec32 z.1 z.2) (f P,g P) := continuous_shiftVec32.continuousAt
  exact ContinuousAt.comp (f := fun Q : A=>(f Q,g Q)) hshift hpair

lemma bCanonicalRow_continuousAt {P : Mat33} (h : (pivotBlock8 (shapePiv8 .product20) P).det≠0) (j : Fin 8) :
    ContinuousAt (fun Q : Mat33=>bCanonicalBasis Q j) P := by
  have hA : Continuous (fun v : Fin 8→E32=>v j) := continuous_apply j
  exact hA.continuousAt.comp (bCanonicalBasis_continuousAt h)

theorem bProjectorH_continuousAt {P : Mat33} (h : (pivotBlock8 (shapePiv8 .product20) P).det≠0) :
    ContinuousAt bProjectorH P :=
  bShift_continuousAt bProjectorCenter (fun Q=>bCanonicalBasis Q 4) (bProjectorCenter_continuousAt h) (bCanonicalRow_continuousAt h 4)

theorem bProjectorT_continuousAt {P : Mat33} (h : (pivotBlock8 (shapePiv8 .product20) P).det≠0) :
    ContinuousAt bProjectorT P :=
  bShift_continuousAt bProjectorCenter (fun Q=>bCanonicalBasis Q 5) (bProjectorCenter_continuousAt h) (bCanonicalRow_continuousAt h 5)

def readHT (H T : E32) : Fin 8 → ℝ :=
  ![H 6,H 5,H 3,T 10,T 9,T 6-T 8*H 6,T 5-T 8*H 5,T 3-T 8*H 3]

lemma readHT_continuousAt {α : Type*} [TopologicalSpace α] {u : α} {H T : α → E32}
    (h : ContinuousAt H u) (t : ContinuousAt T u) :
    ContinuousAt (fun x => readHT (H x) (T x)) u := by
  rw [continuousAt_pi]
  intro i
  have hH (k : Fin 33) : ContinuousAt (fun x => H x k) u := (continuous_apply k).continuousAt.comp h
  have hT (k : Fin 33) : ContinuousAt (fun x => T x k) u := (continuous_apply k).continuousAt.comp t
  fin_cases i
  · exact hH 6
  · exact hH 5
  · exact hH 3
  · exact hT 10
  · exact hT 9
  · exact (hT 6).sub ((hT 8).mul (hH 6))
  · exact (hT 5).sub ((hT 8).mul (hH 5))
  · exact (hT 3).sub ((hT 8).mul (hH 3))

theorem bProjectorPrefixCoords_continuousAt {P : Mat33} (h : (pivotBlock8 (shapePiv8 .product20) P).det≠0) :
    ContinuousAt bProjectorPrefixCoords P := by
  exact readHT_continuousAt (bProjectorH_continuousAt h) (bProjectorT_continuousAt h)

#print axioms monic_row_lower_diff
#print axioms common_pivot_lower
#print axioms common_pivot_poly
#print axioms readHT_continuousAt
#print axioms bCanonical_poly_lower_diff
#print axioms bProjectorPrefixCoords_continuousAt
end
end MultiplicationBudget.DropUnion

end
end PhysicalPart1
