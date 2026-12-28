module

public import AllWeakColumns
public import WeakNormalRows
public import ActualWeakBridge
public import SevenMarkAllRationalPairs
public import StructureCompetition.SevenMarks.AnalyticProgram
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

namespace Chapter10.WeakJacobian
open Matrix
variable {n : ℕ}

theorem Expr.diffAt (e : Expr n) (z : Fin n → ℝ) :
    DifferentiableAt ℝ (fun x : Fin n → ℝ => e.eval x) z := by
  induction e with
  | c q => exact differentiableAt_const _
  | v i => exact (differentiable_apply i).differentiableAt
  | add a b ha hb => simpa only [Expr.eval] using DifferentiableAt.fun_add ha hb
  | mul a b ha hb => simpa only [Expr.eval] using DifferentiableAt.fun_mul ha hb
  | neg a ha => simpa only [Expr.eval] using DifferentiableAt.fun_neg ha

def basisVec (j : Fin n) : Fin n → ℝ := fun i => if i=j then 1 else 0

theorem Expr.jet_sum (e : Expr n) (z w : Fin n → ℝ) :
    e.jet z w = ∑ j : Fin n, e.jet z (basisVec j) * w j := by
  classical
  induction e with
  | c q => simp [Expr.jet]
  | v i =>
    simp only [Expr.jet, basisVec, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b hb hn
      simp [Ne.symm hn]
    · simp
  | add a b ha hb =>
    simp only [Expr.jet, add_mul, Finset.sum_add_distrib, ha, hb]
  | mul a b ha hb =>
    simp only [Expr.jet, add_mul, Finset.sum_add_distrib]
    rw [ha,hb,Finset.sum_mul,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k hk
      ring
    · apply Finset.sum_congr rfl
      intro k hk
      ring
  | neg a ha =>
    simp only [Expr.jet, neg_mul, Finset.sum_neg_distrib, ha]

end Chapter10.WeakJacobian

namespace Chapter10.WeakJacobian.Paper
open Matrix
open Chapter10.SevenMarkRationalCertificate
abbrev Raw45 := Fin 45 → ℝ
def centerR : Raw45 := fun j => (baseQ j : ℝ)

def stackExpr (i j : Fin 7) (k : Fin 45) : Expr 45 :=
  if k.val < 43 then eYout k.val
  else if k.val = 43 then normalExpr (markRat i) else normalExpr (markRat j)

noncomputable def stackFixed (i j : Fin 7) (x : Raw45) : Raw45 :=
  fun k => (stackExpr i j k).eval x

theorem stackFixed_actual (i j : Fin 7) (x : Raw45) (k : Fin 45) :
    stackFixed i j x k =
      if k.val < 43 then ((rawData x).Y).coeff k.val
      else if k.val = 43 then actualNumerator x (markRat i) - (ratioVal (markRat i) : ℝ)*actualDelta x (markRat i)
      else actualNumerator x (markRat j) - (ratioVal (markRat j) : ℝ)*actualDelta x (markRat j) := by
  by_cases h : k.val < 43
  · simpa [stackFixed,stackExpr,h,actual_raw_Y] using denotes_Yout x k.val
  · by_cases hh : k.val = 43
    · simpa [stackFixed,stackExpr,h,hh] using actual_normal_expr x (markRat i)
    · simpa [stackFixed,stackExpr,h,hh] using actual_normal_expr x (markRat j)

theorem stack_jet_basis (i j : Fin 7) (row : Fin 45) (b : Fin 45) :
    (stackExpr i j row).jet centerR (basisVec b) =
    ((Rat.castHom ℝ).mapMatrix (stackPair i j)) row b := by
  have hb : basisVec b = fun k : Fin 45 => (unitQ b k : ℝ) := by
    funext m
    by_cases h : m = b <;> simp [basisVec,unitQ,h]
  rw [hb]
  change (stackExpr i j row).jet (fun k => (baseQ k : ℝ)) (fun k => (unitQ b k : ℝ)) = _
  rw [Expr.jet_ratCast]
  change (↑((stackExpr i j row).jet baseQ (unitQ b)) : ℝ) =
    (↑(stackPair i j row b) : ℝ)
  by_cases h : row.val < 43
  · simp [stackExpr,h,stackPair,rationalPivot,all_output_rows ⟨row.val,h⟩ b]
  · by_cases hh : row.val = 43
    · simp [stackExpr,hh,stackPair,N,allNormalRows]
    · simp [stackExpr,h,hh,stackPair,N,allNormalRows]

theorem stackFixed_kernel (i j : Fin 7) (h : i ≠ j) (w : Raw45)
    (zero : ∀ r, (stackExpr i j r).jet centerR w = 0) : w = 0 := by
  let M := (Rat.castHom ℝ).mapMatrix (stackPair i j)
  have hz : M *ᵥ w = 0 := by
    funext r
    have q := zero r
    rw [Expr.jet_sum] at q
    simp_rw [stack_jet_basis i j r] at q
    exact q
  apply Matrix.mulVec_injective_of_det_ne_zero (allRealPairs_det_ne_zero i j h)
  rw [Matrix.mulVec_zero]
  exact hz

theorem stackFixed_FDeriv_injective (i j : Fin 7) (hij : i ≠ j) :
    Function.Injective (fderiv ℝ (stackFixed i j) centerR) := by
  have hd : DifferentiableAt ℝ (stackFixed i j) centerR :=
    differentiableAt_pi.mpr fun k => (stackExpr i j k).diffAt centerR
  have hk : ∀ w, fderiv ℝ (stackFixed i j) centerR w = 0 → w = 0 := by
    intro w wz
    apply stackFixed_kernel i j hij w
    intro r
    have hp : HasDerivAt (fun t : ℝ => centerR + t • w) w 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).smul_const w).const_add centerR)
    have hd0 : HasFDerivAt (stackFixed i j) (fderiv ℝ (stackFixed i j) centerR) (centerR + (0 : ℝ) • w) := by
      simpa only [zero_smul, add_zero] using hd.hasFDerivAt
    have he := hd0.comp_hasDerivAt 0 hp
    have hr : HasDerivAt (fun t : ℝ => stackFixed i j (centerR + t • w) r) 0 0 := by
      have hproj := (ContinuousLinearMap.proj (R:=ℝ) r).hasFDerivAt.comp_hasDerivAt 0 he
      simpa [wz,Function.comp_def,ContinuousLinearMap.proj_apply] using hproj
    have hjet := (stackExpr i j r).hasDerivAt_real centerR w
    have hr' : HasDerivAt (fun t : ℝ => (stackExpr i j r).eval (fun k => centerR k + t*w k)) 0 0 := by
      change HasDerivAt (fun t : ℝ => (stackExpr i j r).eval (centerR + t • w)) 0 0 at hr
      have hf : (fun t : ℝ => (stackExpr i j r).eval (centerR + t • w)) =
          (fun t : ℝ => (stackExpr i j r).eval (fun k => centerR k + t*w k)) := by
        funext t
        congr 1
      rwa [hf] at hr
    exact hjet.unique hr'
  intro x y eq
  have hz := hk (x-y) (by rw [map_sub,eq,sub_self])
  exact sub_eq_zero.mp hz

#print axioms stackFixed_actual
#print axioms stack_jet_basis
#print axioms stackFixed_kernel
#print axioms stackFixed_FDeriv_injective
end Chapter10.WeakJacobian.Paper
