import ParityChartC1Ideal

/-! # C.2 for the actual positive step followed by the full negative step. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
attribute [local irreducible] pattern

def orthoPair (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (z : Box) : Box :=
  orthoStep η b Length827Bridge.full (-1) (orthoStep η b m 1 z)

def pairRate (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (z : Box) :=
  rate η b m 1 z*rate η b Length827Bridge.full (-1) (orthoStep η b m 1 z)

def pairLongError (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (z : Box) :=
  longError η b m 1 z + (rate η b m 1 z)^2 *
    longError η b Length827Bridge.full (-1) (orthoStep η b m 1 z)

def pairPlane (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (z : Box) :=
  (orthoPair η b m z).2.2

theorem pair_normal_form (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (z : Box) :
    orthoPair η b m z =
      (z.1*pairRate η b m z,z.2.1+z.1^2*pairLongError η b m z,pairPlane η b m z) := by
  let y := orthoStep η b m 1 z
  have hr : y.1 = z.1*rate η b m 1 z := rfl
  have hs : y.2.1 = z.2.1+z.1^2*longError η b m 1 z := rfl
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change y.1*rate η b Length827Bridge.full (-1) y = z.1*pairRate η b m z
    rw [hr,pairRate]
    ring
  · change y.2.1+y.1^2*longError η b Length827Bridge.full (-1) y =
      z.2.1+z.1^2*pairLongError η b m z
    rw [hr,hs,pairLongError]
    ring

theorem pair_at_zero {η : ℝ} (hη : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (m : Choice) (s : ℝ) (z : Plane) :
    orthoPair η b m (0,s,z) = (0,s,idealStep η b Length827Bridge.full (-1) s
       (idealStep η b m 1 s z)) := by
  unfold orthoPair
  rw [orthoStep_zero hη hb,orthoStep_zero hη hb]

theorem physical_pair {η : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hη : 0 < η) (hb : b 0 = unitAxis) {z : Box}
    (hs : 0 < z.2.1) (m : Choice)
    (h₁ : live L (signedRow η b 1 z).2 = pattern m)
    (hq₁ : rate η b m 1 z ≠ 0)
    (hsy : 0 < (orthoStep η b m 1 z).2.1)
    (h₂ : live L (signedRow η b (-1) (orthoStep η b m 1 z)).2 = pattern Length827Bridge.full)
    (hq₂ : rate η b Length827Bridge.full (-1) (orthoStep η b m 1 z) ≠ 0) :
    unpack (Z η 2 (rowEq.symm (signedRow η b 1 z))) =
      signedRow η b 1 (orthoPair η b m z) := by
  have hfst := physical_ortho_step hη hb hs (by norm_num : (1:ℝ)^2=1) m hq₁ h₁
  have hsnd := physical_ortho_step hη hb hsy (by norm_num : (-1:ℝ)^2=1)
    Length827Bridge.full hq₂ h₂
  have hrow (S : State) : rowEq S = unpack S := rfl
  have hre : Z η 1 (rowEq.symm (signedRow η b 1 z)) =
      rowEq.symm (signedRow η b (-1) (orthoStep η b m 1 z)) := by
    apply rowEq.injective
    simp only [ContinuousLinearEquiv.apply_symm_apply,hrow]
    exact hfst
  rw [←reset η (rowEq.symm (signedRow η b 1 z)) 1 1,hre]
  simpa only [neg_neg,orthoPair] using hsnd

theorem ideal_small_step_limit (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) {s : ℝ} (hq : qRay s ≠ 0) (z : Plane) :
    idealStep 0 b Length827Bridge.full (-1) s (idealStep 0 b m 1 s z) =
      ((qRay s)^2)⁻¹ • (z+fixedGradient b m-qRay s • fixedGradient b Length827Bridge.full) := by
  simp only [idealStep,idealRate,show sideScale 0 = 0 by simp [sideScale],zero_pow
    (by norm_num : (2:ℕ) ≠ 0), mul_zero,sub_zero,one_smul,neg_one_smul,smul_add,smul_smul]
  apply Prod.ext <;> simp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst_neg,Prod.snd_neg,Prod.fst_sub,Prod.snd_sub,smul_eq_mul] <;> field_simp [hq] <;> ring

#print axioms pair_normal_form
#print axioms physical_pair
#print axioms ideal_small_step_limit


end MAIS.CoinLine.ParityChart
