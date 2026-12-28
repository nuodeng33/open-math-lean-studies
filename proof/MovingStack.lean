module

public import MovingMarkFullRank
public import StructureCompetition.SevenMarks.Inverse

@[expose] public section

namespace Chapter10.WeakJacobian
open scoped ContDiff
theorem Expr.analyticAt {n : ℕ} (e : Expr n) (z : Fin n → ℝ) :
    AnalyticAt ℝ (fun x : Fin n → ℝ => e.eval x) z := by
  induction e with
  | c q => exact analyticAt_const
  | v i => simp only [Expr.eval]; apply ContDiffAt.analyticAt; fun_prop
  | add a b ha hb => simpa only [Expr.eval] using ha.fun_add hb
  | mul a b ha hb => simpa only [Expr.eval] using ha.fun_mul hb
  | neg a ha => simpa only [Expr.eval] using ha.fun_neg
end Chapter10.WeakJacobian
namespace Chapter10.WeakJacobian.Paper
open Filter Topology
open StructureCompetition.PencilSelection StructureCompetition.SignedGluing StructureCompetition.SevenMarks
noncomputable section

def stackMoving (u v : Raw45 → ℝ) (x : Raw45) : Raw45 :=
  fun k => if k.val < 43 then (rawData x).Y.coeff k.val
    else if k.val = 43 then movingNormal u x else movingNormal v x

theorem fixed_component (i j : Fin 7) (k : Fin 45) :
    (fun x => stackFixed i j x k) =
    (fun x => if k.val < 43 then (rawData x).Y.coeff k.val
      else if k.val = 43 then fixedNormal i x else fixedNormal j x) := by
  funext x
  rw [stackFixed_actual]
  rfl

theorem output_analytic (k : ℕ) :
    AnalyticAt ℝ (fun x : Raw45 => (rawData x).Y.coeff k) centerR := by
  have e := (eYout k).analyticAt centerR
  convert e using 1
  funext x
  rw [actual_raw_Y]
  exact (denotes_Yout x k).symm

theorem stackMoving_analytic (i j : Fin 7) (u v : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u centerR) (hv : AnalyticAt ℝ v centerR)
    (hu0 : u centerR = posR i) (hv0 : v centerR = posR j) :
    AnalyticAt ℝ (stackMoving u v) centerR := by
  apply analyticAt_pi_iff.mpr
  intro k
  by_cases h : k.val < 43
  · simpa [stackMoving,h] using output_analytic k.val
  · by_cases q : k.val = 43
    · simpa [stackMoving,h,q] using movingNormal_analytic i u hu hu0
    · simpa [stackMoving,h,q] using movingNormal_analytic j v hv hv0

theorem stackMoving_FDeriv_eq (i j : Fin 7) (u v : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u centerR) (hv : AnalyticAt ℝ v centerR)
    (hu0 : u centerR = posR i) (hv0 : v centerR = posR j) :
    fderiv ℝ (stackMoving u v) centerR = fderiv ℝ (stackFixed i j) centerR := by
  have hm := (stackMoving_analytic i j u v hu hv hu0 hv0).differentiableAt
  have hf : DifferentiableAt ℝ (stackFixed i j) centerR :=
    differentiableAt_pi.mpr fun k => (stackExpr i j k).diffAt centerR
  apply ContinuousLinearMap.ext
  intro w
  funext k
  have hcomp : ∀ (G : Raw45 → Raw45), DifferentiableAt ℝ G centerR →
      fderiv ℝ (fun x => G x k) centerR = (ContinuousLinearMap.proj (R:=ℝ) k) ∘L fderiv ℝ G centerR := by
    intro G hG
    have h := (ContinuousLinearMap.proj (R:=ℝ) k).hasFDerivAt.comp centerR hG.hasFDerivAt
    exact h.fderiv
  have he : fderiv ℝ (fun x => stackMoving u v x k) centerR =
      fderiv ℝ (fun x => stackFixed i j x k) centerR := by
    rw [fixed_component]
    by_cases h : k.val < 43
    · simp [stackMoving,h]
    · by_cases q : k.val = 43
      · simpa [stackMoving,h,q] using movingNormal_deriv i u hu hu0
      · simpa [stackMoving,h,q] using movingNormal_deriv j v hv hv0
  rw [hcomp _ hm,hcomp _ hf] at he
  exact congrArg (fun L : Raw45 →L[ℝ] ℝ => L w) he

theorem stackMoving_injective (i j : Fin 7) (hne : i ≠ j) (u v : Raw45 → ℝ)
    (hu : AnalyticAt ℝ u centerR) (hv : AnalyticAt ℝ v centerR)
    (hu0 : u centerR = posR i) (hv0 : v centerR = posR j) :
    Function.Injective (fderiv ℝ (stackMoving u v) centerR) := by
  rw [stackMoving_FDeriv_eq i j u v hu hv hu0 hv0]
  exact stackFixed_FDeriv_injective i j hne

#print axioms stackMoving_FDeriv_eq
#print axioms stackMoving_injective
end
end Chapter10.WeakJacobian.Paper
