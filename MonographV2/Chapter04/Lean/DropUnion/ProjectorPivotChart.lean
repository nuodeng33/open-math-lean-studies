module
public import DropUnion.ACFiniteCharts
public import Mathlib.Topology.Instances.Matrix
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Set Filter Topology Polynomial
open scoped Matrix
noncomputable section

def pivotBlock8 (d : Fin 8 → Fin 33) (P : Mat33) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => P (d i) (d j)

def pivotReadBasis8 (d : Fin 8 → Fin 33) (P : Mat33) (j : Fin 8) : E32 :=
  fun r => ∑ k : Fin 8, P r (d k) * (pivotBlock8 d P)⁻¹ k j

theorem continuous_pivotBlock8 (d : Fin 8 → Fin 33) :
    Continuous (pivotBlock8 d) := by
  exact continuous_matrix fun i j => (continuous_apply (d j)).comp (continuous_apply (d i))

theorem pivotReadBasis8_continuousAt (d : Fin 8 → Fin 33) {P : Mat33}
    (hP : (pivotBlock8 d P).det≠0) : ContinuousAt (pivotReadBasis8 d) P := by
  have hI : ContinuousAt (fun A : Mat33 => (pivotBlock8 d A)⁻¹) P := by
    apply ContinuousAt.comp (continuousAt_matrix_inv _ ?_) (continuous_pivotBlock8 d).continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hP
  apply continuousAt_pi.mpr
  intro j
  apply continuousAt_pi.mpr
  intro r
  have hterm : ∀ k : Fin 8, ContinuousAt (fun A : Mat33 => A r (d k) * (pivotBlock8 d A)⁻¹ k j) P :=
    fun k => by
      have hleft : ContinuousAt (fun A : Mat33 => A r (d k)) P :=
        ((continuous_apply (d k)).comp (continuous_apply r)).continuousAt
      have hentry : Continuous (fun A : Matrix (Fin 8) (Fin 8) ℝ => A k j) := (continuous_apply j).comp (continuous_apply k)
      have hright : ContinuousAt (fun A : Mat33 => (pivotBlock8 d A)⁻¹ k j) P :=
        hentry.continuousAt.comp hI
      exact hleft.mul hright
  have hsum : ∀ s : Finset (Fin 8), ContinuousAt (fun A : Mat33 => ∑ k ∈ s, A r (d k) * (pivotBlock8 d A)⁻¹ k j) P := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuousAt_const
    | @insert k s hk ih =>
      simp only [Finset.sum_insert hk]
      exact (hterm k).add ih
  exact hsum Finset.univ

theorem pivotReadBasis8_coords (d : Fin 8 → Fin 33) {P : Mat33}
    (hd : (pivotBlock8 d P).det≠0) (i j : Fin 8) :
    pivotReadBasis8 d P j (d i) = if i=j then 1 else 0 := by
  have h := Matrix.mul_nonsing_inv (pivotBlock8 d P) (isUnit_iff_ne_zero.mpr hd)
  have h' := congrFun (congrFun h i) j
  simpa [pivotReadBasis8,pivotBlock8,Matrix.mul_apply,Matrix.one_apply] using h'

theorem pivotReadBasis8_independent (d : Fin 8 → Fin 33) {P : Mat33}
    (hd : (pivotBlock8 d P).det≠0) : LinearIndependent ℝ (pivotReadBasis8 d P) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hi := congrFun hc (d i)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at hi
  simp only [pivotReadBasis8_coords d hd] at hi
  rw [Finset.sum_eq_single i] at hi
  · simpa using hi
  · intro j _ hji
    simp [Ne.symm hji]
  · simp

theorem pivotReadBasis8_fixes (d : Fin 8 → Fin 33) {P : Mat33} (hP : P∈Gr8)
    (i : Fin 8) : matVec33 P (pivotReadBasis8 d P i)=pivotReadBasis8 d P i := by
  obtain ⟨F,hF,rfl⟩ := hP
  rw [←mem_subspaceOfProj_iff]
  have hc : ∀ k : Fin 8, (fun r : Fin 33=>projOfFrame F r (d k))∈subspaceOfProj (projOfFrame F) := by
    intro k
    rw [mem_subspaceOfProj_iff]
    have he : (fun r : Fin 33=>projOfFrame F r (d k)) = matVec33 (projOfFrame F) (ebasis (d k)) := by
      ext r; simp [matVec33,ebasis]
    rw [he,←matVec33_matMul33,projOfFrame_idem hF]
  have heq : pivotReadBasis8 d (projOfFrame F) i =
      ∑ k : Fin 8, ((pivotBlock8 d (projOfFrame F))⁻¹ k i) • (fun r : Fin 33=>projOfFrame F r (d k)) := by
    ext r; simp [pivotReadBasis8,mul_comm]
  rw [heq]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hc k)

theorem pivotReadBasis8_span (d : Fin 8 → Fin 33) {P : Mat33} (hP : P∈Gr8)
    (hd : (pivotBlock8 d P).det≠0) :
    Submodule.span ℝ (Set.range (pivotReadBasis8 d P))=subspaceOfProj P :=
  ((eq_projOfFrame_gramSchmidt8_of_fixes hP (pivotReadBasis8_independent d hd)
    (pivotReadBasis8_fixes d hP)).1).symm

/-- Canonical recovered basis on the original Grassmannian chart, with moving-base
continuity. No chosen intermediate frame enters its definition. -/
theorem projector_pivot_chart (d : Fin 8 → Fin 33) {P : Mat33} (hP : P∈Gr8)
    (hd : (pivotBlock8 d P).det≠0) :
    ContinuousAt (pivotReadBasis8 d) P ∧ LinearIndependent ℝ (pivotReadBasis8 d P) ∧
      Submodule.span ℝ (Set.range (pivotReadBasis8 d P))=subspaceOfProj P ∧
      ∀ i j : Fin 8,pivotReadBasis8 d P j (d i)=if i=j then 1 else 0 :=
  ⟨pivotReadBasis8_continuousAt d hd,pivotReadBasis8_independent d hd,
    pivotReadBasis8_span d hP hd,pivotReadBasis8_coords d hd⟩

def pivotEvalBasis8 (d : Fin 8 → Fin 33) (G : Fin 8 → E32) : Matrix (Fin 8) (Fin 8) ℝ :=
  fun i j => G j (d i)

/-- If an actual spanning frame G has invertible pivot evaluation, the canonical
projector principal pivot block is invertible. -/
theorem pivotBlock8_det_ne_of_basis (d : Fin 8 → Fin 33) {P : Mat33} (hP : P∈Gr8)
    {G : Fin 8 → E32} (hfix : ∀ j,matVec33 P (G j)=G j)
    (hd : (pivotEvalBasis8 d G).det≠0) :
    (pivotBlock8 d P).det≠0 := by
  obtain ⟨F,hF,rfl⟩ := hP
  have hG : ∀ j, G j∈Submodule.span ℝ (Set.range F) := by
    intro j
    rw [← subspaceOfProj_projOfFrame hF,mem_subspaceOfProj_iff]
    exact hfix j
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun _).mp (hG j)
  let U : Matrix (Fin 8) (Fin 8) ℝ := pivotEvalBasis8 d F
  let C : Matrix (Fin 8) (Fin 8) ℝ := fun i j=>c j i
  have hGmat : pivotEvalBasis8 d G = U*C := by
    ext i j
    have he := congrFun (hc j) (d i)
    simp [pivotEvalBasis8,U,C,mul_comm] at he ⊢
    exact he.symm
  have hU : U.det≠0 := by
    rw [hGmat,Matrix.det_mul] at hd
    exact (mul_ne_zero_iff.mp hd).1
  have hblock : pivotBlock8 d (projOfFrame F)=U*Uᵀ := by
    ext i j; rfl
  rw [hblock,Matrix.det_mul,Matrix.det_transpose]
  exact mul_ne_zero hU hU

#print axioms projector_pivot_chart
#print axioms pivotBlock8_det_ne_of_basis
end
end MultiplicationBudget.DropUnion
