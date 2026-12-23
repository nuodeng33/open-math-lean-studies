module

public import StructureCompetition.IsolatedGaps.ClosedCone
public import StructureCompetition.MomentComparison.Directions

/-! The ordinary ascending coefficients with their Euclidean norm give a genuine readout cone. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module MomentComparison Metric Set
open scoped Polynomial
noncomputable section

abbrev EuclideanAt (d : ℕ) := EuclideanSpace ℝ (Fin (d+1))

def readCoeffs (d : ℕ) : EuclideanAt d ≃L[ℝ] VectorAt d :=
  PiLp.continuousLinearEquiv 2 ℝ _

def closedModel (l : Level) (c : ℝ) : Cone (EuclideanAt l.degree) where
  carrier := (readCoeffs l.degree) ⁻¹' closure (total l c)
  closed := isClosed_closure.preimage (readCoeffs l.degree).continuous
  smul a x hx := by
    rw [mem_preimage,map_smul]
    exact closure_scale hx a
  spans := by
    let e := readCoeffs l.degree
    let B := e ⁻¹' (closure (total l c))
    obtain ⟨x,hx⟩ := closure_interior l c
    apply Submodule.eq_top_of_nonempty_interior'
    have he : e ⁻¹' interior (closure (total l c)) ⊆ (Submodule.span ℝ B : Set (EuclideanAt l.degree)) :=
      fun y h => Submodule.subset_span (show e y ∈ closure (total l c) from interior_subset h)
    exact ⟨e.symm x,interior_maximal he (isOpen_interior.preimage e.continuous)
      (by rw [mem_preimage,ContinuousLinearEquiv.apply_symm_apply];exact hx)⟩

theorem cone_zero_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E]
    (K : Cone E) (h₀ : 0 ∈ K.carrier) : K.error = 0 ↔ ∀ x, x ∈ K.carrier := by
  constructor
  · intro he x
    by_cases h : x = 0
    · exact h ▸ h₀
    have hn := norm_ne_zero_iff.mpr h
    let y := ‖x‖⁻¹ • x
    have hy : ‖y‖ = 1 := by
      dsimp only [y]
      rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hn]
    have hm : K.miss y = 0 := le_antisymm ((K.miss_le hy).trans_eq he) (K.miss_nonneg _)
    have hs := (K.closed.mem_iff_infDist_zero (show K.carrier.Nonempty from ⟨0,h₀⟩)).mpr hm
    simpa only [y,smul_inv_smul₀ hn] using K.smul ‖x‖ hs
  intro hall
  obtain ⟨x,_,hw⟩ := K.worst
  exact hw.symm.trans (infDist_zero_of_mem (hall x))

def jointError (l : Level) (c : ℝ) := (closedModel l c).error

theorem joint_zero (l : Level) (c : ℝ) :
    jointError l c = 0 ↔ 1/2 ≤ |displacement l c| := by
  have hz : 0 ∈ (closedModel l c).carrier := by
    change readCoeffs l.degree 0 ∈ closure (total l c)
    rw [map_zero]
    exact lower_zero l c
  rw [jointError,cone_zero_iff _ hz,← total_dense]
  constructor
  · intro h x
    obtain ⟨y,rfl⟩ := (readCoeffs l.degree).surjective x
    exact h y
  exact fun h x => h (readCoeffs l.degree x)

end

end StructureCompetition.IsolatedGaps
