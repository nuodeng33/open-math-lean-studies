import ParityChartC2

/-! # Original guard after one half-stroke, as a true affine form plus a smooth error.
For a tied site the expression is unchanged by the (nonzero) amplitude normalization. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed
attribute [local irreducible] pattern

def guardNumerator (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) (z : Box) : Plane :=
  z.2.2+σ • chartGradient η b m+z.1 • planeError η b m σ z

theorem orthoStep_tied_gate (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (σ : ℝ)
    (m : Choice) (z : Box) {i : Site} (hi : H i=0) (hq : rate η b m σ z ≠ 0) :
    g (signedRow η b (-σ) (orthoStep η b m σ z)).2 i =
      (sideScale η*z.1)*g (planeH b (guardNumerator η b m σ z)) i := by
  let y := orthoStep η b m σ z
  have h₁ : rayGate η y.2.1 i = 0 := by
    rw [rayGate,terminal,ray_height,hi,Int.cast_zero,mul_zero]
  have hr : y.1 = z.1 * rate η b m σ z := rfl
  have hx : y.2.2 = (rate η b m σ z)⁻¹ • guardNumerator η b m σ z := rfl
  change g (signedRow η b (-σ) y).2 i = _
  rw [signedRow_gate,h₁,zero_add,transverseGate,hr,hx,planeH_smul]
  rw [show g ((rate η b m σ z)⁻¹ • planeH b (guardNumerator η b m σ z)) i =
    (rate η b m σ z)⁻¹*g (planeH b (guardNumerator η b m σ z)) i by exact scaled_gate _ _ _]
  field_simp [hq] <;> ring

theorem orthoStep_tied_guard {η : ℝ} (hη : 0 < η) (b : OrthonormalBasis (Fin 3) ℝ E3)
    (m : Choice) (σ : ℝ) {z : Box} (hr : 0 < z.1) {i : Site} (hi : H i=0)
    (hq : rate η b m σ z ≠ 0) :
    i ∈ live L (signedRow η b (-σ) (orthoStep η b m σ z)).2 ↔
      0 < g (planeH b (guardNumerator η b m σ z)) i := by
  rw [mem_live,orthoStep_tied_gate η b σ m z hi hq]
  exact mul_pos_iff_of_pos_left (mul_pos (side_pos hη) hr)

theorem guardNumerator_affine {η : ℝ} (hη : 0 < η)
    (b : OrthonormalBasis (Fin 3) ℝ E3) (m : Choice) (z : Box) (i : Site) :
    g (planeH b (guardNumerator η b m 1 z)) i =
      ⟪siteN i,planeE b (z.2.2+fixedGradient b m)⟫ +
       z.1*g (planeH b (planeError η b m 1 z)) i := by
  rw [guardNumerator,one_smul,gradient_fixed hη,planeH_add,planeH_smul]
  rw [show planeE b (z.2.2+fixedGradient b m) =
    hiddenE (planeH b (z.2.2+fixedGradient b m)) by simp [planeH],gate_as_inner]
  simp only [g,gate,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

#print axioms orthoStep_tied_guard
#print axioms guardNumerator_affine


end MAIS.CoinLine.ParityChart
