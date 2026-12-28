module
public import NineRecover
public import NineSliceDerivative
public import NineTopDerivative

/-! Transfer regularity from the 31 weighted centered labels to all 33
coefficients and all 33 slots of the original ordered program. -/
@[expose] public section
namespace MultiplicationBudget.Nine
open Polynomial OrderedB Filter Topology
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

theorem weighted_diff {s : ℝ} {x : Vec} (hr : (fderiv ℝ (family s) x).IsInvertible) :
    DifferentiableAt ℝ (family s) x := by
  obtain ⟨e,he⟩ := hr
  by_contra h
  have hz := fderiv_zero_of_not_differentiableAt h
  have heq : (1 : Vec) = 0 := by
    apply e.injective
    change e.toContinuousLinearMap 1 = e.toContinuousLinearMap 0
    rw [he,hz]
    rfl
  exact one_ne_zero heq

def sectionMap (s : ℝ) (u : Vec) := realize (input s u)

theorem centered_derivative {s : ℝ} {x : Vec} (hs : s ≠ 0) (hx : delta x ≠ 0)
    (hr : (fderiv ℝ (family s) x).IsInvertible) (v : Vec) :
    let g := sectionMap s x
    let w := fderiv ℝ (sectionMap s) x v
    let d := fderiv ℝ ordered g w
    d 31 = 0 ∧ d 32 = 0 ∧
    ∀ i : Ix, d ⟨i.val,by omega⟩ = s ^ out i * fderiv ℝ (family s) x v i := by
  have ds : HasFDerivAt (sectionMap s) (fderiv ℝ (sectionMap s) x) x :=
    (slice_diff hs hx).hasFDerivAt
  have h := (ordered_differentiable _).hasFDerivAt.comp x ds
  have h₀ : (fun u => (ordered ∘ sectionMap s) u 31) = fun _ => 0 := by
    funext u
    change (raw (sectionMap s u)).coeff 31 = 0
    rw [(raw_top _).2, show sectionMap s u 0 = 0 from rfl,mul_zero,mul_zero]
  have h₁ : (fun u => (ordered ∘ sectionMap s) u 32) = fun _ => 1 := by
    funext u
    exact (raw_top (sectionMap s u)).1
  have h31 := hasFDerivAt_pi'.mp h 31
  have h32 := hasFDerivAt_pi'.mp h 32
  rw [h₀] at h31
  rw [h₁] at h32
  refine ⟨DFunLike.congr_fun (h31.unique (hasFDerivAt_const _ _)) v,
    DFunLike.congr_fun (h32.unique (hasFDerivAt_const _ _)) v,fun i => ?_⟩
  have hf := (hasFDerivAt_pi'.mp (weighted_diff hr).hasFDerivAt i).const_mul (s ^ out i)
  let j : Fin 33 := ⟨i.val,by omega⟩
  have near : (fun u => (ordered ∘ sectionMap s) u j) =ᶠ[𝓝 x]
      (fun u => s ^ out i * family s u i) := by
    have cd : Continuous delta := by unfold delta; fun_prop
    filter_upwards [cd.continuousAt.eventually_ne hx] with u hu
    change (raw (realize (input s u))).coeff i.val = _
    rw [(scaled_program hs hu (y := family s u) rfl).2]
    exact congrFun (AffineB.values_target (output s (family s u))) i
  exact DFunLike.congr_fun ((hasFDerivAt_pi'.mp h j).unique
    (hf.congr_of_eventuallyEq near)) v

theorem ordered_regular {s : ℝ} {x : Vec} (hs : s ≠ 0)
    (hx : delta x ≠ 0) (hr : (fderiv ℝ (family s) x).IsInvertible) :
    (fderiv ℝ (fun g : OrderedB.Slots ℝ => OrderedB.vec (OrderedB.raw g))
      (realize (input s x))).IsInvertible := by
  apply complete_rows (g := sectionMap s x) rfl rfl
  intro y h31 h32
  let u : Vec := fun i => y ⟨i.val,by omega⟩ / s ^ out i
  have surj : Function.Surjective (fderiv ℝ (family s) x) := by
    obtain ⟨e,he⟩ := hr
    rw [← he]
    exact e.surjective
  obtain ⟨v,hv⟩ := surj u
  refine ⟨fderiv ℝ (sectionMap s) x v,?_⟩
  obtain ⟨a,b,c⟩ := centered_derivative hs hx hr v
  funext j
  by_cases hj : j.val < 31
  · exact (c ⟨j.val,hj⟩).trans (by rw [hv]; exact mul_div_cancel₀ _ (pow_ne_zero _ hs))
  have h : j = 31 ∨ j = 32 := by omega
  rcases h with rfl|rfl
  · exact a.trans h31.symm
  exact b.trans h32.symm

#print axioms centered_derivative
#print axioms ordered_regular
end
end MultiplicationBudget.Nine
