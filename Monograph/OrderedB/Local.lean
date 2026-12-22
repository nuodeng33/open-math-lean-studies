module

public import OrderedB.Top
public import OrderedB.Jet
import all MatrixCertificates.MultiplicationRank32Coefficients
import all MatrixCertificates.MultiplicationRank32Model

/-! Nonzero sampled Jacobian gives a real coefficient neighborhood, including the centered fiber. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Chart
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

open scoped Matrix

def vec {R : Type*} [CommRing R] (p : R[X]) : Slots R := fun i => p.coeff i.val

def weights (b : Bool) (x : R33) : Slots ℝ := fun i => point b i + x i

def outputs (b : Bool) (x : R33) := vec (raw (weights b x))

theorem sampled (b : Bool) (x : R33) (i : Fin 33) :
    germMap (out b) x i = (raw (weights b x)).eval (i.val:ℝ) := by
  have hs := program_map (fun g : Germ => g.f x) (fun _ _ => rfl) (fun _ _ => rfl)
    (params b) (cst 0) (cst 1) (cst i.val)
  have he := program_map (Polynomial.eval (i.val:ℝ)) (fun _ _ => Polynomial.eval_add)
    (fun _ _ => Polynomial.eval_mul) (C ∘ weights b x) 0 1 X
  change (program (params b) (cst 0) (cst 1) (cst i.val)).f x = _
  rw [hs]
  change program (weights b x) 0 1 (i.val:ℝ) = _
  simpa only [raw,Function.comp_def,eval_C,eval_X,eval_zero,eval_one] using he.symm

def vand (K : Type*) [CommRing K] := Matrix.vandermonde (fun i : Fin 33 => (i.val:K))

theorem grid (b : Bool) (x : R33) :
    (vand ℝ) *ᵥ outputs b x = germMap (out b) x := by
  funext i
  rw [sampled,Polynomial.eval_eq_sum_range' ((raw_budget _).2.trans_lt (by decide : 32 < 33))]
  change (∑ j : Fin 33, ((i.val:ℝ)^j.val)*(raw (weights b x)).coeff j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (i.val:ℝ)^j*(raw (weights b x)).coeff j) 33]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm ..

theorem strict_matrix (b : Bool) : HasStrictFDerivAt (outputs b) (fderiv ℝ (outputs b) 0) 0 ∧
    sampleJac b ℝ =
      (vand ℝ) * LinearMap.toMatrix' (fderiv ℝ (outputs b) 0).toLinearMap := by
  have hinj : Function.Injective (vand ℝ).mulVecLin := Rank32.grid_inj
  let e : R33 ≃L[ℝ] R33 :=
    (LinearEquiv.ofBijective (vand ℝ).mulVecLin
      ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have back : (fun v => e.symm (germMap (out b) v)) = outputs b := by
    funext x
    rw [← grid]
    exact e.symm_apply_apply _
  have hs : HasStrictFDerivAt (germMap (out b)) (germD (out b)) 0 :=
    hasStrictFDerivAt_pi'.mpr fun i => (out b i).ok
  have h := e.symm.hasStrictFDerivAt.comp 0 hs
  rw [back] at h
  rw [h.hasFDerivAt.fderiv]
  refine ⟨h,?_⟩
  have he : (vand ℝ).mulVecLin.comp
      ((e.symm : R33 →L[ℝ] R33).comp (germD (out b))).toLinearMap =
      (germD (out b)).toLinearMap := by
    apply LinearMap.ext
    exact fun v => e.apply_symm_apply _
  rw [← sample_matrix,← he,LinearMap.toMatrix'_comp]
  simp

theorem lift_real (b : Bool) (hu : IsUnit (sampleJac b (ZMod 101)).det) :
    (sampleJac b ℝ).det ≠ 0 :=
  Rank32.lift_det (sampleJac b ℤ) _ _ (sample_map _ _) (sample_map _ _) hu

theorem regular (b : Bool) (hu : IsUnit (sampleJac b (ZMod 101)).det) :
    (LinearMap.toMatrix' (fderiv ℝ (outputs b) 0).toLinearMap).det ≠ 0 := by
  have h := lift_real b hu
  rw [(strict_matrix b).2,Matrix.det_mul] at h
  exact right_ne_zero_of_mul h

theorem near_zero (b : Bool) (hu : IsUnit (sampleJac b (ZMod 101)).det) :
    Set.range (outputs b) ∈ 𝓝 (outputs b 0) :=
  Rank32.open_coords (outputs b) _ _ (strict_matrix b).1 rfl (regular b hu)

end
end MultiplicationBudget.OrderedB
