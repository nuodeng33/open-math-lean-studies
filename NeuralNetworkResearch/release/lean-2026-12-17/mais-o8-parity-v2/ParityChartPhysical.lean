import ParityChartRotate
import ParityLocal
import ParitySegment
/-! # Exact chart for the physical O8-Parity training row, §5 -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal
open MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def axis := hiddenE V
def unitAxis : E3 := ‖axis‖⁻¹ • axis
def longScale (η : ℝ) := ‖axis‖ / √η
def sideScale (η : ℝ) := η*eps/(2*(L:ℝ)^2)
def chartConstant (η : ℝ) := sideScale η ^ 2 * ‖axis‖ / √η

theorem axis_norm_pos : 0 < ‖axis‖ := by
  refine norm_pos_iff.mpr ?_
  intro h
  have hx : (0:ℝ)^2 = size V := by
    rw [←norm_zero (E:=E3),←h,axis,hiddenE_norm_sq,size]
    ring
  linarith [constants.2.1]

theorem unitAxis_norm : ‖unitAxis‖ = 1 := by
  rw [unitAxis,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr axis_norm_pos),
    inv_mul_cancel₀ axis_norm_pos.ne']

theorem exists_axis_basis : ∃ b : OrthonormalBasis (Fin 3) ℝ E3, b 0 = unitAxis := by
  classical
  let S : Set (Fin 3) := {0}
  let v : Fin 3 → E3 := fun _ => unitAxis
  have hv : Orthonormal ℝ (S.restrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext ((show i.1 = 0 from i.2).trans (show j.1 = 0 from j.2).symm)
    subst j
    simp [v,Set.restrict_apply,real_inner_self_eq_norm_sq,unitAxis_norm]
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜:=ℝ) (ι:=Fin 3))
  exact ⟨b,hb 0 rfl⟩

theorem long_pos {η : ℝ} (he : 0 < η) : 0 < longScale η :=
  div_pos axis_norm_pos (Real.sqrt_pos.mpr he)

theorem side_pos {η : ℝ} (he : 0 < η) : 0 < sideScale η := by
  unfold sideScale eps L
  positivity

def chart (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) :=
  rot b ∘ scale (longScale η) (sideScale η)
  
theorem chart_fst (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (x : Box) :
    (chart η b x).1 = x.1 := rfl

theorem chart_hidden {η : ℝ} (he : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (x : Box) :
    hiddenE (chart η b x).2 = hiddenE (terminal η x.2.1) +
      (sideScale η*x.1) • (x.2.2.1 • b 1 + x.2.2.2 • b 2) := by
  let y := scale (longScale η) (sideScale η) x
  change hiddenE (hiddenE.symm (b.repr.symm (hiddenE y.2))) = _
  rw [MeasurableEquiv.apply_symm_apply]
  conv_lhs => rw [←b.sum_repr (b.repr.symm (hiddenE y.2))]
  simp only [LinearIsometryEquiv.apply_symm_apply]
  change (∑ i : Fin 3, (fun i => hiddenE y.2 i) i • b i) = _
  rw [hiddenE_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,Finset.sum_empty,Matrix.cons_val_zero,
    Fin.succ_zero_eq_one, Fin.reduceSucc,add_zero,hb]
  have hh : (longScale η*x.2.1) • unitAxis = hiddenE (terminal η x.2.1) := by
    rw [terminal,ray,hiddenE_smul,longScale,unitAxis,smul_smul]
    change _ • axis = _ • axis
    congr 1
    field_simp [axis_norm_pos.ne', (Real.sqrt_pos.mpr he).ne']
  simp only [y,scale,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,hh,smul_add,smul_smul]
  rfl

theorem chart_jac (η r : ℝ) : jac (longScale η) (sideScale η) r = chartConstant η * r^2 := by
  unfold jac longScale chartConstant
  ring

theorem chart_event_m {η : ℝ} (he : 0 < η) (b : OrthonormalBasis (Fin 3) ℝ E3)
    {E : Set Box} (hE : E ⊆ positive) (hEm : MeasurableSet E) :
    MeasurableSet (chart η b '' E) := by
  rw [chart,Set.image_comp]
  exact (rot b).measurableSet_image.mpr (scale_event_m (long_pos he) (side_pos he) hE hEm)

def G (β : ℝ) (z : Box) := ENNReal.ofReal (exp (-β*energy z))

theorem Gm (β : ℝ) : Measurable (G β) := by unfold G energy; fun_prop

theorem physical_chart_mass {η β : ℝ} (he : 0 < η) (hb : 0 < β)
    (b : OrthonormalBasis (Fin 3) ℝ E3)
    {E : Set Box} (hE : E ⊆ positive) (hEm : MeasurableSet E) :
    ENNReal.ofReal (mass (unpack.symm '' (chart η b '' E)) β) =
      ∫⁻ x in E, ENNReal.ofReal (chartConstant η*x.1^2) * G β (chart η b x) := by
  rw [mass,Set.preimage_image_eq _ unpack.symm.injective]
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_energy (neg_neg_of_pos hb)).restrict
    (Eventually.of_forall fun x => (exp_pos _).le)]
  simp only [←chart_jac]
  exact rot_scale_jacobian (long_pos he) (side_pos he) b hE hEm (Gm β)

#print axioms exists_axis_basis
#print axioms chart_hidden
#print axioms physical_chart_mass


end MAIS.CoinLine.ParityChart
