import ParityChartActualStrips

/-! # Exact orthonormal reconstruction without division by the readout. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

def planeE (b : OrthonormalBasis (Fin 3) ℝ E3) (z : Plane) : E3 :=
  z.1 • b 1+z.2 • b 2

def planeH (b : OrthonormalBasis (Fin 3) ℝ E3) (z : Plane) : Hidden3 :=
  hiddenE.symm (planeE b z)

theorem hiddenE_symm_add (x y : E3) : hiddenE.symm (x+y) = hiddenE.symm x + hiddenE.symm y := by
  apply hiddenE.injective
  rw [MeasurableEquiv.apply_symm_apply,hiddenE_add,MeasurableEquiv.apply_symm_apply,
    MeasurableEquiv.apply_symm_apply]

theorem hiddenE_symm_smul (c : ℝ) (x : E3) : hiddenE.symm (c • x) = c • hiddenE.symm x := by
  apply hiddenE.injective
  rw [MeasurableEquiv.apply_symm_apply,hiddenE_smul,MeasurableEquiv.apply_symm_apply]

theorem planeH_add (b : OrthonormalBasis (Fin 3) ℝ E3) (x y : Plane) :
    planeH b (x+y) = planeH b x+planeH b y := by
  unfold planeH planeE
  simp only [Prod.fst_add,Prod.snd_add,add_smul,←hiddenE_symm_add]
  congr 1
  abel

theorem planeH_smul (b : OrthonormalBasis (Fin 3) ℝ E3) (c : ℝ) (x : Plane) :
    planeH b (c • x) = c • planeH b x := by
  unfold planeH planeE
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_smul,←smul_add,hiddenE_symm_smul]

def planeOf (b : OrthonormalBasis (Fin 3) ℝ E3) (U : Hidden3) : Plane :=
  (b.repr (hiddenE U) 1,b.repr (hiddenE U) 2)

def longOf (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (U : Hidden3) : ℝ :=
  b.repr (hiddenE U) 0 / longScale η

theorem terminal_add (η s t : ℝ) : terminal η (s+t) = terminal η s + terminal η t := by
  simp only [terminal,ray,add_div,add_smul]

theorem terminal_smul (η c s : ℝ) : terminal η (c*s) = c • terminal η s := by
  simp only [terminal,ray,mul_div_assoc,mul_smul]

theorem hiddenE_terminal {η : ℝ} (he : 0 < η) (s : ℝ) :
    hiddenE (terminal η s) = (longScale η*s) • unitAxis := by
  rw [terminal,ray,hiddenE_smul,unitAxis,smul_smul,longScale]
  change _ • axis = _ • axis
  congr 1
  field_simp [axis_norm_pos.ne', (Real.sqrt_pos.mpr he).ne']

theorem reconstruct_hidden {η : ℝ} (he : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (U : Hidden3) :
    U = terminal η (longOf η b U) + planeH b (planeOf b U) := by
  apply hiddenE.injective
  rw [hiddenE_add,hiddenE_terminal he,planeH,MeasurableEquiv.apply_symm_apply,planeE,longOf,
    mul_div_cancel₀ _ (long_pos he).ne',←hb]
  conv_lhs => rw [←b.sum_repr (hiddenE U)]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,Finset.sum_empty,
    Fin.succ_zero_eq_one, Fin.reduceSucc,add_zero,planeOf]

def signedRow (η : ℝ) (b : OrthonormalBasis (Fin 3) ℝ E3) (σ : ℝ) (z : Box) : Row :=
  (σ*z.1,terminal η z.2.1+(sideScale η*z.1) • planeH b z.2.2)

theorem signedRow_pos {η : ℝ} (he : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (z : Box) :
    signedRow η b 1 z = chart η b z := by
  apply Prod.ext
  · simp only [signedRow,one_mul,chart_fst]
  · apply hiddenE.injective
    rw [chart_hidden he hb]
    simp only [signedRow,hiddenE_add,hiddenE_smul,planeH,
      MeasurableEquiv.apply_symm_apply,planeE]

theorem terminal_longOf_eq {η : ℝ} (he : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (U : Hidden3) :
    longOf η b U = √η * longitudinal U := by
  rw [longOf,OrthonormalBasis.repr_apply_apply,hb,unitAxis,real_inner_smul_left,longScale]
  unfold longitudinal
  have hd : ⟪axis, hiddenE U⟫ = dot V U := by
    simp only [PiLp.inner_apply,RCLike.inner_apply',RCLike.conj_to_real]
    change ∑ i : Fin 3, (fun j => hiddenE V j) i * (fun j => hiddenE U j) i = _
    rw [hiddenE_apply,hiddenE_apply]
    simp [Fin.sum_univ_succ,dot]
    ring
  have hs : size V = ‖axis‖^2 := by rw [axis,hiddenE_norm_sq]; unfold size; ring
  rw [hd,hs]
  field_simp [axis_norm_pos.ne', (Real.sqrt_pos.mpr he).ne']

#print axioms signedRow_pos
#print axioms reconstruct_hidden


end MAIS.CoinLine.ParityChart
