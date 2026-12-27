module

public import ReflectionB.Jacobian
import all MatrixCertificates.MultiplicationRank32Coefficients
import all MatrixCertificates.MultiplicationRank32Model

/-! Link the sampled matrix to the coefficient-space derivative at every real source point. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB Chart Filter Topology Polynomial Rank32
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

open scoped Matrix

def translated (w : Slots ℝ) (x : R33) := vec (raw (w + x))

def move (w : Slots ℝ) (i : Fin 33) : Chart.Germ :=
  let A := (ContinuousLinearMap.proj i : R33 →L[ℝ] ℝ)
  ⟨fun z => w i + A z,A,by
    simpa only [zero_add] using!
      (hasStrictFDerivAt_const (𝕜 := ℝ) (x := (0:R33)) (w i)).fun_add A.hasStrictFDerivAt⟩

def evalAt (w : Slots ℝ) (i : Fin 33) := program (move w) (cst 0) (cst 1) (cst i.val)

lemma sample_matrix (w : Slots ℝ) :
    LinearMap.toMatrix' (germD (evalAt w)).toLinearMap = samples w := by
  ext i j
  have h := program_map (readJet j) (readJet_add j) (readJet_mul j)
    (move w) (cst 0) (cst 1) (cst i.val)
  have hp : readJet j ∘ move w = direction w j := by
    funext k
    by_cases h : k=j <;> simp [readJet,move,direction,h]
  rw [hp] at h
  rw [LinearMap.toMatrix'_apply]
  exact congrArg Jet.slope h

lemma sampled (w : Slots ℝ) (x : R33) (i : Fin 33) :
    germMap (evalAt w) x i = (raw (w+x)).eval (i.val:ℝ) := by
  have hs := program_map (fun g : Chart.Germ => g.f x) (fun _ _ => rfl) (fun _ _ => rfl)
    (move w) (cst 0) (cst 1) (cst i.val)
  have he := program_map (Polynomial.eval (i.val:ℝ)) (fun _ _ => Polynomial.eval_add)
    (fun _ _ => Polynomial.eval_mul) (C ∘ (w+x)) 0 1 X
  change (program (move w) (cst 0) (cst 1) (cst i.val)).f x = _
  rw [hs]
  change program (w+x) 0 1 (i.val:ℝ) = _
  simpa only [raw,Function.comp_def,eval_C,eval_X,eval_zero,eval_one] using he.symm

lemma grid (w : Slots ℝ) (x : R33) :
    (vand ℝ) *ᵥ translated w x = germMap (evalAt w) x := by
  funext i
  rw [sampled,Polynomial.eval_eq_sum_range' ((raw_budget _).2.trans_lt (by decide : 32 < 33))]
  change (∑ j : Fin 33, ((i.val:ℝ)^j.val)*(raw (w+x)).coeff j.val) = _
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (i.val:ℝ)^j*(raw (w+x)).coeff j) 33]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm ..

theorem strict (w : Slots ℝ) :
    HasStrictFDerivAt (translated w) (fderiv ℝ (translated w) 0) 0 ∧
    samples w = vand ℝ * LinearMap.toMatrix' (fderiv ℝ (translated w) 0).toLinearMap := by
  have hinj : Function.Injective (vand ℝ).mulVecLin := Rank32.grid_inj
  let e : R33 ≃L[ℝ] R33 :=
    (LinearEquiv.ofBijective (vand ℝ).mulVecLin
      ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have back : (fun v => e.symm (germMap (evalAt w) v)) = translated w := by
    funext x
    rw [← grid]
    exact e.symm_apply_apply _
  have hs : HasStrictFDerivAt (germMap (evalAt w)) (germD (evalAt w)) 0 :=
    hasStrictFDerivAt_pi'.mpr fun i => (evalAt w i).ok
  have h := e.symm.hasStrictFDerivAt.comp 0 hs
  rw [back] at h
  rw [h.hasFDerivAt.fderiv]
  refine ⟨h,?_⟩
  have he : (vand ℝ).mulVecLin.comp
      ((e.symm : R33 →L[ℝ] R33).comp (germD (evalAt w))).toLinearMap =
      (germD (evalAt w)).toLinearMap := by
    apply LinearMap.ext
    exact fun v => e.apply_symm_apply _
  rw [← sample_matrix,← he,LinearMap.toMatrix'_comp]
  simp

end
end MultiplicationBudget.ReflectionB
