module

public import TR03.GaussRotate
public import TR03.GaussExp
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! Uniform Gaussian trace tails for positive contractions on both sides. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Gauss
open Matrix MeasureTheory ProbabilityTheory
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

variable [DecidableEq ι] [DecidableEq κ]

private theorem rotate {A : Sq ι} (ha : A.PosSemidef) (ha' : (1-A).PosSemidef) :
    ∃ (U : Ortho ι) (a : ι → ℝ), (∀ i, 0 ≤ a i) ∧ (∀ i, a i ≤ 1) ∧
       A = U.val * diagonal a * U.valᵀ ∧ A.trace = ∑ i, a i := by
  let U : Ortho ι := ha.isHermitian.eigenvectorUnitary
  let a := ha.isHermitian.eigenvalues
  have he : A = U.val * diagonal a * U.valᵀ := by
    have h := ha.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply,Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at h
    exact h
  refine ⟨U,a,ha.eigenvalues_nonneg,?_,he,?_⟩
  · have ht := ha'.conjTranspose_mul_mul_same U.val
    rw [conjTranspose_eq_transpose_of_trivial,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_one,orth,he,← Matrix.mul_assoc,← Matrix.mul_assoc,
      orth,Matrix.one_mul,Matrix.mul_assoc,orth,Matrix.mul_one] at ht
    intro i
    have h := ht.diag_nonneg (i := i)
    simpa only [Matrix.sub_apply,Matrix.one_apply_eq,diagonal_apply_eq,sub_nonneg] using h
  · rw [he,Matrix.trace_mul_cycle,orth,Matrix.one_mul,trace_diagonal]

private theorem form (a : ι → ℝ) (b : κ → ℝ) (U : Sq ι) (V : Sq κ) (G : Matrix ι κ ℝ) :
    ((U * diagonal a * Uᵀ) * G * (V * diagonal b * Vᵀ) * Gᵀ).trace =
      ∑ i, ∑ j, (a i * b j) * ((Uᵀ * G * V) i j)^2 := by
  let X := Uᵀ * G * V
  have h : ((U * diagonal a * Uᵀ) * G * (V * diagonal b * Vᵀ) * Gᵀ).trace =
      (diagonal a * X * diagonal b * Xᵀ).trace := by
    unfold X
    simp only [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm U]
    simp only [Matrix.mul_assoc]
  rw [h,Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.transpose_apply]
  unfold X
  ring

private theorem weights {A : Sq ι} {B : Sq κ}
    (ha : A.PosSemidef) (ha' : (1-A).PosSemidef)
    (hb : B.PosSemidef) (hb' : (1-B).PosSemidef) :
    ∃ (w : ι → κ → ℝ) (f : Matrix ι κ ℝ → Matrix ι κ ℝ),
      (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j ≤ 1) ∧
      (∑ i, ∑ j, w i j) = A.trace * B.trace ∧
      MeasurePreserving f (law ι κ) (law ι κ) ∧
      (∀ G, (A * G * B * Gᵀ).trace = ∑ i, ∑ j, w i j * (f G i j)^2) := by
  obtain ⟨U,a,ha₀,ha₁,hA,ht⟩ := rotate ha ha'
  obtain ⟨V,b,hb₀,hb₁,hB,hs⟩ := rotate hb hb'
  refine ⟨fun i j => a i * b j,fun G => U.valᵀ * G * V.val,?_,?_,?_,?_,?_⟩
  · exact fun i j => mul_nonneg (ha₀ i) (hb₀ j)
  · exact fun i j => (mul_le_of_le_one_left (hb₀ j) (ha₁ i)).trans (hb₁ j)
  · rw [ht,hs,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
  · exact (right V).comp (left (star U))
  · intro G
    rw [hA,hB]
    exact form a b U.val V.val G

theorem trace_upper {A : Sq ι} {B : Sq κ}
    (ha : A.PosSemidef) (ha' : (1-A).PosSemidef)
    (hb : B.PosSemidef) (hb' : (1-B).PosSemidef)
    {M : ℝ} (hM : 16 * (A.trace * B.trace) ≤ M) :
    (law ι κ).real {G | M ≤ (A * G * B * Gᵀ).trace} ≤ Real.exp (-M / 8) := by
  obtain ⟨w,f,h₀,h₁,hs,hf,he⟩ := weights ha ha' hb hb'
  rw [← hs] at hM
  have h := upper w h₀ h₁ hM
  have hm : MeasurableSet {G : Matrix ι κ ℝ | M ≤ ∑ i, ∑ j, w i j * (G i j)^2} :=
    isClosed_le continuous_const (by fun_prop) |>.measurableSet
  rw [← hf.measureReal_preimage hm.nullMeasurableSet] at h
  simp_rw [he]
  exact h

theorem trace_lower {A : Sq ι} {B : Sq κ}
    (ha : A.PosSemidef) (ha' : (1-A).PosSemidef)
    (hb : B.PosSemidef) (hb' : (1-B).PosSemidef) :
    (law ι κ).real {G | (A * G * B * Gᵀ).trace ≤ (A.trace * B.trace) / 4} ≤
      Real.exp (-(A.trace * B.trace) / 8) := by
  obtain ⟨w,f,h₀,h₁,hs,hf,he⟩ := weights ha ha' hb hb'
  have h := lower w h₀ h₁
  have hm : MeasurableSet {G : Matrix ι κ ℝ |
      (∑ i, ∑ j, w i j * (G i j)^2) ≤ (∑ i, ∑ j, w i j) / 4} :=
    isClosed_le (by fun_prop) continuous_const |>.measurableSet
  rw [← hf.measureReal_preimage hm.nullMeasurableSet] at h
  simp_rw [he,← hs]
  exact h


theorem trace_mean {A : Sq ι} {B : Sq κ}
    (ha : A.PosSemidef) (ha' : (1-A).PosSemidef)
    (hb : B.PosSemidef) (hb' : (1-B).PosSemidef) :
    (∫ G, (A * G * B * Gᵀ).trace ∂law ι κ) = A.trace * B.trace := by
  obtain ⟨w,f,_,_,hs,hf,he⟩ := weights ha ha' hb hb'
  have hn (i : ι) (j : κ) :
      MeasurePreserving (fun G => f G i j) (law ι κ) (gaussianReal 0 1) := by
    have h : MeasurePreserving (fun G : Matrix ι κ ℝ => G i j)
        (law ι κ) (gaussianReal 0 1) := by
      apply of_pack Matrix.measurable_apply
      exact measurePreserving_eval (fun _ : ι × κ => gaussianReal 0 1) (i,j)
    exact h.comp hf
  have hsq : (∫ x : ℝ, x^2 ∂gaussianReal 0 1) = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa using hv
  have hi (i : ι) (j : κ) :
      Integrable (fun G => w i j * (f G i j)^2) (law ι κ) :=
    ((hn i j).integrable_comp (g := fun x => x^2) (by fun_prop) |>.mpr
      (memLp_id_gaussianReal 2).integrable_sq).const_mul _
  simp_rw [he,← hs]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul,← integral_map (hn i j).measurable.aemeasurable
    (f := fun x : ℝ => x^2) (by fun_prop),(hn i j).map_eq,hsq,mul_one]

end TR03.Gauss
