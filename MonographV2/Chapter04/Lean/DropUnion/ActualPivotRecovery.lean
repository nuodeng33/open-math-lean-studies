module
public import DropUnion.ProjectorPivotChart
public import Mathlib.LinearAlgebra.Matrix.Block
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def shapePiv8 (s : Rank32.Shape) (i : Fin 8) : Fin 33 :=
  ⟨wirePivotDeg s i,Nat.lt_succ_of_le ((wirePolyBasis35_triangular s 0).2.1 i)⟩

theorem shapePiv8_mono (s : Rank32.Shape) : StrictMono (shapePiv8 s) := by
  intro i j hij
  exact (wirePolyBasis35_triangular s 0).1 hij

theorem normBasis25_pivot_det (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    (pivotEvalBasis8 (shapePiv8 s) (normBasis25 s u)).det=1 := by
  let A := pivotEvalBasis8 (shapePiv8 s) (normBasis25 s u)
  have htri : A.IsUpperTriangular := by
    intro i j hji
    change (normPolyBasis25 s u j).coeff (wirePivotDeg s i)=0
    exact (normPolyBasis25_triangular s u j).1 _ ((wirePolyBasis35_triangular s 0).1 hji)
  have hdiag : ∀ i,A i i=1 := fun i => (normPolyBasis25_triangular s u i).2
  rw [Matrix.det_of_isUpperTriangular htri]
  simp [hdiag]

theorem normProj25_frame_fixes (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    normProj25 s u∈Gr8 ∧ ∀ i,matVec33 (normProj25 s u) (normBasis25 s u i)=normBasis25 s u i := by
  obtain ⟨hF,hspan⟩ := span_gramSchmidt8 (linearIndependent_normBasis25 s u)
  refine ⟨⟨_,hF,rfl⟩,fun i=>?_⟩
  rw [←mem_subspaceOfProj_iff,normProj25,subspaceOfProj_projOfFrame hF,hspan]
  exact Submodule.subset_span ⟨i,rfl⟩

theorem actual_norm_pivot_det (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    (pivotBlock8 (shapePiv8 s) (normProj25 s u)).det≠0 :=
  pivotBlock8_det_ne_of_basis _ (normProj25_frame_fixes s u).1
    (normProj25_frame_fixes s u).2 (by rw [normBasis25_pivot_det]; exact one_ne_zero)

theorem actualSpaces_shape_pivot_det (s : Rank32.Shape) {P : Mat33}
    (hP : P ∈ (match s with
      | .square16=>ActualSpacesA
      | .product20=>ActualSpacesB
      | .product24=>ActualSpacesC)) :
    (pivotBlock8 (shapePiv8 s) P).det≠0 := by
  obtain ⟨u,rfl⟩ := actualSpaces_subset_range_normProj25 s hP
  exact actual_norm_pivot_det s u

/-- Any vector in the actual projector range is exactly reconstructed from its selected
pivot coordinates, using the frame-free continuous canonical basis. -/
theorem pivotReadBasis8_reconstruct (d : Fin 8 → Fin 33) {P : Mat33}
    (hP : P∈Gr8) (hd : (pivotBlock8 d P).det≠0) {x : E32}
    (hx : matVec33 P x=x) :
    x=∑ j : Fin 8, x (d j) • pivotReadBasis8 d P j := by
  have hmem : x∈Submodule.span ℝ (Set.range (pivotReadBasis8 d P)) := by
    rw [pivotReadBasis8_span d hP hd,mem_subspaceOfProj_iff]; exact hx
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hmem
  have hcoord : ∀ i, c i=x (d i) := by
    intro i
    have hi := congrFun hc (d i)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,pivotReadBasis8_coords d hd] at hi
    rw [Finset.sum_eq_single i] at hi
    · simpa using hi
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  simpa only [hcoord] using hc.symm

/-- At each true ordinary-pivot A/B/C space, the chart of projectors is locally
available and its canonical basis converges along every convergent projector family. -/
theorem actual_shape_canonical_basis_limit (s : Rank32.Shape) {P : Mat33}
    (hP : P∈(match s with
      | .square16=>ActualSpacesA
      | .product20=>ActualSpacesB
      | .product24=>ActualSpacesC))
    {α : Type*} {f : Filter α} {Q : α → Mat33} (hQ : Tendsto Q f (𝓝 P)) :
    Tendsto (fun t=>pivotReadBasis8 (shapePiv8 s) (Q t)) f
      (𝓝 (pivotReadBasis8 (shapePiv8 s) P)) ∧
    ∀ᶠ t in f, (pivotBlock8 (shapePiv8 s) (Q t)).det≠0 := by
  have hd := actualSpaces_shape_pivot_det s hP
  refine ⟨(pivotReadBasis8_continuousAt _ hd).tendsto.comp hQ,?_⟩
  have hdet : Tendsto (fun t=>(pivotBlock8 (shapePiv8 s) (Q t)).det) f
      (𝓝 (pivotBlock8 (shapePiv8 s) P).det) :=
    ((continuous_pivotBlock8 (shapePiv8 s)).matrix_det.continuousAt.tendsto).comp hQ
  exact hdet.eventually_ne hd

#print axioms actualSpaces_shape_pivot_det
#print axioms pivotReadBasis8_reconstruct
#print axioms actual_shape_canonical_basis_limit
end
end MultiplicationBudget.DropUnion
