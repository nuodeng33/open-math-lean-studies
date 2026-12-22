module

public import Refinements.Estimates
public import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Differentiate the actual product-20 circuit on the entire closed source cube. -/
@[expose] public section
namespace MultiplicationBudget.SharpCube
open Polynomial Filter Topology MatrixCertificates.Dyadic MultiplicationBudget.Cubic32
open scoped Matrix
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

structure Encloses (x : V 33) (a : Jet 33) (f : V 33 → ℝ) : Prop where
  value : a.val.Mem (f x)
  rows : ∃ L : V 33 →L[ℝ] ℝ, HasStrictFDerivAt f L x ∧
    ∀ j, (a.slope j).Mem (L (Pi.single j 1))

variable {x : V 33} {a b : Jet 33} {f g : V 33 → ℝ}

lemma Encloses.constant {c : ℝ} {i : I} (h : i.Mem c) :
    Encloses x ⟨i,fun _ => 0⟩ (fun _ => c) :=
  ⟨h,0,hasStrictFDerivAt_const _ _,fun _ => I.mem_zero⟩

lemma Encloses.add (ha : Encloses x a f) (hb : Encloses x b g) :
    Encloses x (a+b) (f+g) := by
  obtain ⟨A,hd,hm⟩ := ha.rows
  obtain ⟨B,he,hn⟩ := hb.rows
  exact ⟨ha.value.add hb.value,A+B,hd.add he,fun j => (hm j).add (hn j)⟩

lemma Encloses.mul (ha : Encloses x a f) (hb : Encloses x b g) :
    Encloses x (a*b) (f*g) := by
  obtain ⟨A,hd,hm⟩ := ha.rows
  obtain ⟨B,he,hn⟩ := hb.rows
  refine ⟨ha.value.mul hb.value,_,hd.mul he,fun j => ?_⟩
  let e : V 33 := Pi.single j 1
  change (a.slope j*b.val + a.val*b.slope j).Mem (f x * B e + g x * A e)
  rw [add_comm,mul_comm (g x)]
  exact ((hm j).mul hb.value).add (ha.value.mul (hn j))

theorem parameter_derivative (d : Box) (hx : x ∈ domain d) (k : Fin 35) :
    Encloses x (inputJet d k) (fun y => par d y k) := by
  refine ⟨(input_cover d k).value x hx,?_⟩
  cases h : d.slot k with
  | none =>
    simp only [inputJet,par,h]
    exact ⟨0,hasStrictFDerivAt_const _ _,fun _ => I.mem_zero⟩
  | some j =>
    let L := (ContinuousLinearMap.proj j : V 33 →L[ℝ] ℝ)
    simp only [par,h]
    refine ⟨L,?_,fun i => ?_⟩
    · simpa only [zero_add] using!
        (hasStrictFDerivAt_const (𝕜 := ℝ) (scaled (d.center k)) x).fun_add L.hasStrictFDerivAt
    · rw [inputJet,h]
      change ((0:I) + (if i = j then 1 else 0)).Mem ((Pi.single i 1 : V 33) j)
      by_cases he : i=j
      · subst i
        rw [ite_eq_left (show j = j from rfl),Pi.single_eq_same]
        simpa only [zero_add] using I.mem_zero.add I.mem_one
      · rw [ite_eq_right he,Pi.single_eq_of_ne (Ne.symm he)]
        simpa only [zero_add] using I.mem_zero.add I.mem_zero

variable {D : Data}

theorem system_derivative (d : Box) (hx : x ∈ domain d) (i : Fin 33) :
    Encloses x (chart (inputJet d) i) (fun y => chart (par d y) i) := by
  let ps := fun k y => par d y k
  have h := chart_rel (Encloses x) (Encloses.constant I.mem_zero) (Encloses.constant I.mem_one)
    (fun {_ _ _ _} ha hb => ha.add hb) (fun {_ _ _ _} ha hb => ha.mul hb)
    (inputJet d) ps (parameter_derivative d hx) i
  have he : chart ps i = (fun w => chart (par d w) i) := by
    funext w
    exact chart_rel (fun (f : V 33 → ℝ) (a : ℝ) => f w = a) rfl rfl
      (fun {_ _ _ _} h1 h2 => congrArg₂ (· + ·) h1 h2) (fun {_ _ _ _} h1 h2 => congrArg₂ (· * ·) h1 h2)
      ps (par d w) (fun _ => rfl) i
  rwa [he] at h

theorem derivative_mem (H : Valid D) (hx : x ∈ domain D.d) :
    HasStrictFDerivAt (F D) (fderiv ℝ (F D) x) x ∧
    ∀ i j, (D.ji i j).Mem (LinearMap.toMatrix' (fderiv ℝ (F D) x).toLinearMap i j) := by
  choose L hd hm using fun i => (system_derivative D.d hx i).rows
  have h : HasStrictFDerivAt (F D) (ContinuousLinearMap.pi L) x :=
    hasStrictFDerivAt_pi'.mpr hd
  rw [h.hasFDerivAt.fderiv]
  refine ⟨h,fun i j => ?_⟩
  rw [← jac_eq H,LinearMap.toMatrix'_apply]
  exact hm i j

theorem derivative_bound (H : Valid D) (hx : x ∈ domain D.d) :
    ‖ContinuousLinearMap.id ℝ (V 33) -
      (lin (R D)).toContinuousLinearMap.comp (fderiv ℝ (F D) x)‖ ≤ scaled D.lip := by
  let S := LinearMap.toMatrix' (fderiv ℝ (F D) x).toLinearMap
  have hs : ∀ i j, (D.ji i j).Mem (S i j) := (derivative_mem H hx).2
  have hl := scaled_nonneg H.lip
  refine ContinuousLinearMap.opNorm_le_bound _ hl fun v => ?_
  have he : S *ᵥ v = fderiv ℝ (F D) x v := by
    change S.mulVecLin v = _
    rw [show S.mulVecLin = _ from LinearMap.mulVecLin_toMatrix' _]
    rfl
  change ‖v - (R D) *ᵥ fderiv ℝ (F D) x v‖ ≤ _
  rw [← he,Matrix.mulVec_mulVec,show v - (R D*S) *ᵥ v = (1-R D*S) *ᵥ v
      by rw [Matrix.sub_mulVec,Matrix.one_mulVec]]
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hl (norm_nonneg _))).mpr fun i => ?_
  rw [Real.norm_eq_abs]
  have hv (j : Fin 33) : |v j| ≤ ‖v‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_le_pi_norm v j
  exact (dot_abs_bound (err_mem (matrix_mem D) hs i) hv (norm_nonneg v)).trans
    (mul_le_mul_of_nonneg_right (scaled_mono (H.rows i).1) (norm_nonneg _))

end MultiplicationBudget.SharpCube
