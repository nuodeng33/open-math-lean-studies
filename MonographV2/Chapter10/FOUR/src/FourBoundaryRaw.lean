import FourBoundaryEpsilon
import FourRawChart
import FourRawDegree
open Polynomial Filter SignBudget
open scoped Topology
namespace MF01.FourBoundary
noncomputable section

theorem trialH_degree (j : Fin 7 → ℝ) (b a : ℝ) : (trialH j b a).natDegree ≤ 8 := by
  simp only [trialH,leadingH,Fin.sum_univ_succ]
  compute_degree!

theorem trialR_degree (k : Fin 6 → ℝ) (b a : ℝ) : (actualR k b a).natDegree ≤ 5 := by
  simp only [actualR,trialK,Fin.sum_univ_succ]
  compute_degree!

theorem trialH_top (j : Fin 7 → ℝ) (b a : ℝ) :
    (trialH j b a).coeff 8 = 1 ∧ (trialH j b a).coeff 7 = 0 := by
  simp only [trialH, leadingH, Fin.sum_univ_succ, coeff_add, coeff_C_mul, coeff_X_add_C_pow]
  norm_num [Nat.choose]
  ring

def inputJ (j : Fin 7 → ℝ) : Poly := ∑ n : Fin 7, C (j n) * X^n.val
def inputK (k : Fin 6 → ℝ) : Poly := ∑ n : Fin 6, C (k n) * X^n.val
def trialOutput (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (σ b ε : ℝ) : Poly :=
  C σ * ((C ε * X^8 + C b * X^7 + inputJ j)^2 + inputK k)

theorem actual_eval (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (σ b ε x : ℝ)
    (hb : b ≠ 0) (he : ε ≠ 0) :
    let a := b/(8*ε)
    (trialOutput j k σ b ε).eval x = σ*ε^2*((trialH j b a).eval (x+a)^2 +
      (actualR k b a).eval (x+a)) := by
  dsimp
  have hden : 8*(b/(8*ε))/b = ε⁻¹ := by field_simp
  have hba : 8*(b/(8*ε)) = b/ε := by ring
  simp only [trialOutput, trialH, leadingH, actualR, trialK,inputJ,inputK,
    eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_finsetSum, Fin.sum_univ_succ]
  rw [hden,hba]
  simp only [add_neg_cancel_right]
  field_simp

theorem trial_lift_feasible (j : Fin 7 → ℝ) (k : Fin 6 → ℝ) (σ b ε : ℝ)
    (hb : b ≠ 0) (he : ε ≠ 0)
    (s t e F G : ℝ)
    (_hA : actualAlpha j b (b/(8*ε)) = -2*s*t)
    (hV : (actualR k b (b/(8*ε))).coeff 6 = -2*e*F)
    (hW : (actualR k b (b/(8*ε))).coeff 5 = -2*e*G)
    (hZ : actualZ j k b (b/(8*ε)) = actualAlpha j b (b/(8*ε))*e^2-2*F*G) :
    Feasible 4 (trialOutput j k σ b ε) := by
  let a := b/(8*ε)
  let H := trialH j b a
  let R := actualR k b a
  let h : Fin 7 → ℝ := fun i => H.coeff i
  let r : Fin 5 → ℝ := fun i => R.coeff i
  let α := actualAlpha j b a
  have hH : ∀ x : ℝ, (highPoly a h α).eval x = H.eval (x+a) := by
    intro x
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le (trialH_degree j b a))]
    simp only [highPoly,eval_add,eval_mul,eval_pow,eval_C,eval_X,Finset.sum_range_succ]
    dsimp [h,α,actualAlpha,H]
    rw [(trialH_top j b a).1,(trialH_top j b a).2]
    ring
  have hR : ∀ x : ℝ, (lowPoly a h r (-2*e*F) (-2*e*G) (α*e^2-2*F*G)).eval x = R.eval (x+a) := by
    intro x
    rw [eval_eq_sum_range' (show R.natDegree < 7 from (trialR_degree k b a).trans_lt (by decide))]
    simp only [lowPoly,eval_add,eval_mul,eval_pow,eval_C,eval_X,Finset.sum_range_succ]
    rw [← hV,← hW,← hZ,R_six_zero]
    dsimp [h,r,H,R,actualZ]
    ring
  have eq : trialOutput j k σ b ε = C (σ*ε^2) *((highPoly a h α)^2+
      lowPoly a h r (-2*e*F) (-2*e*G) (α*e^2-2*F*G)) := by
    apply Polynomial.funext
    intro x
    rw [eval_mul,eval_C,eval_add,eval_pow,hH,hR,actual_eval j k σ b ε x hb he]
  rw [eq]
  exact span_chart_feasible _ _ _ _ _ _ _ _

#print axioms trial_lift_feasible
end
end MF01.FourBoundary
