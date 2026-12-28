module
public import MatrixCertificates.MultiplicationScaling
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section

open Set MeasureTheory Polynomial MultiplicationBudget Matrix
open scoped BigOperators ENNReal
namespace ChapterSixVolume
noncomputable section

def coeffDilation {ι : Type*} (d : ι → ℝ) (x : ι → ℝ) : ι → ℝ := fun i => d i*x i

theorem dilation_inverse {ι : Type*} (d : ι → ℝ) (hd : ∀ i, d i≠0) (x : ι→ℝ) :
    coeffDilation (fun i=> (d i)⁻¹) (coeffDilation d x)=x := by
  funext i
  simp only [coeffDilation, ←mul_assoc,inv_mul_cancel₀ (hd i),one_mul]

theorem dilation_img_eq {ι : Type*} (d : ι → ℝ) (hd : ∀ i, d i≠0) (S : Set (ι→ℝ)) :
    coeffDilation d '' S = coeffDilation (fun i => (d i)⁻¹) ⁻¹' S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    change coeffDilation (fun i => (d i)⁻¹) (coeffDilation d y) ∈ S
    rw [dilation_inverse d hd y]
    exact hy
  · intro h
    refine ⟨coeffDilation (fun i=>(d i)⁻¹) x,h,?_⟩
    funext i
    simp only [coeffDilation,←mul_assoc,mul_inv_cancel₀ (hd i),one_mul]

theorem dilation_measurable {ι : Type*} [Fintype ι] (d : ι → ℝ) :
    Measurable (coeffDilation d) := by
  apply Measurable.of_eval
  intro i
  exact measurable_const.mul (measurable_pi_apply i)

theorem dilation_image_measurable {ι : Type*} [Fintype ι]
    (d : ι→ℝ) (hd : ∀ i,d i≠0) {S : Set (ι→ℝ)} (hS : MeasurableSet S) :
    MeasurableSet (coeffDilation d '' S) := by
  rw [dilation_img_eq d hd S]
  exact (dilation_measurable _) hS

theorem dilation_volume {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι→ℝ) (hd : ∀ i, 0<d i) {S : Set (ι→ℝ)} (hS : MeasurableSet S) :
    volume (coeffDilation d '' S) = ENNReal.ofReal (∏ i,d i) * volume S := by
  let M := Matrix.diagonal d
  have hdet : M.det = ∏ i,d i := Matrix.det_diagonal
  have hprod : 0 < ∏ i,d i := Finset.prod_pos fun i _=>hd i
  have hn : M.det ≠ 0 := hdet ▸ hprod.ne'
  have hmap := Real.smul_map_diagonal_volume_pi hn
  have hM : (M.mulVecLin : (ι→ℝ)→(ι→ℝ)) = coeffDilation d := by
    funext x i
    simp [M, coeffDilation, Matrix.mulVecLin_diagonal]
  change ENNReal.ofReal |M.det| • Measure.map M.mulVecLin volume = volume at hmap
  rw [hM,hdet,abs_of_pos hprod] at hmap
  have himg := dilation_image_measurable d (fun i=>(hd i).ne') hS
  have hpre : coeffDilation d ⁻¹' (coeffDilation d '' S) = S := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      have hh := congrArg (coeffDilation (fun i=>(d i)⁻¹)) he
      simp only [dilation_inverse d (fun i=>(hd i).ne')] at hh
      exact hh ▸ hy
    · intro hx
      exact ⟨x,hx,rfl⟩
  have hv := congrArg (fun μ : Measure (ι→ℝ) => μ (coeffDilation d '' S)) hmap
  rw [smul_apply,Measure.map_apply (dilation_measurable d) himg,hpre,smul_eq_mul] at hv
  exact hv.symm

def centeredPoly (r : ℕ) (x : Fin (r-1) → ℝ) : ℝ[X] :=
  X^r + ∑ i, C (x i)*X^i.val

def weightedRows (r : ℕ) (L : ℝ) (x : Fin (r-1) → ℝ) : Fin (r-1) → ℝ :=
  coeffDilation (fun i => L^(r-i.val)) x

theorem centeredPoly_dilate (r : ℕ) (L : ℝ) (hL : L≠0) (x : Fin (r-1)→ℝ) :
    centeredPoly r (weightedRows r L x) =
      L^r • (centeredPoly r x).comp (C L⁻¹ * X) := by
  have hh (i : Fin (r-1)) : i.val ≤ r := by omega
  unfold centeredPoly weightedRows coeffDilation
  simp only [Polynomial.add_comp,Polynomial.pow_comp,Polynomial.X_comp,Polynomial.sum_comp,
    Polynomial.mul_comp,Polynomial.C_comp,smul_add,Finset.smul_sum]
  congr 1
  · rw [mul_pow,← Polynomial.C_pow, ← Polynomial.smul_eq_C_mul,smul_smul,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hL),one_smul]
  · apply Finset.sum_congr rfl
    intro i _
    have he : L^(r-i.val) * L^i.val = L^r := by rw [←pow_add,Nat.sub_add_cancel (hh i)]
    have hf : L^r * (L⁻¹)^i.val = L^(r-i.val) := by rw [inv_pow,←he]; field_simp
    rw [mul_pow,← Polynomial.C_pow, Polynomial.smul_eq_C_mul,←mul_assoc,←Polynomial.C_mul,
      ←mul_assoc,←Polynomial.C_mul,show L^r*x i*(L⁻¹)^i.val = L^(r-i.val)*x i by linear_combination x i*hf]

/-- Every actual legal circuit on the unit box transfers to the entire weighted dilation. -/
theorem weightedComputes (r m : ℕ) (L : ℝ) (hL : 0<L) (x : Fin (r-1)→ℝ)
    (h : Computes (inputs ℝ) m (centeredPoly r x)) :
    Computes (inputs ℝ) m (centeredPoly r (weightedRows r L x)) := by
  rw [centeredPoly_dilate r L hL.ne']
  exact (h.rescaleInput L⁻¹).scaleOutput (L^r)

#print axioms dilation_volume
#print axioms weightedComputes
end
end ChapterSixVolume
