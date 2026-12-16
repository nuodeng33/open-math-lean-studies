import ParityChartEntry11
/-! # The genuine entry trajectories and the bounded transverse chart of Appendix C.1. -/
noncomputable section
namespace MAIS.CoinLine.ParityChart
open MeasureTheory Set Real Filter
open scoped Topology ENNReal RealInnerProductSpace
open MAIS.CoinLine MAIS.CoinLine.Parity MAIS.CoinLine.Parity.Original MAIS.CoinLine.Mixed

theorem hiddenE_sub (x y : Hidden3) : hiddenE (x-y) = hiddenE x-hiddenE y := by
  rw [sub_eq_add_neg,hiddenE_add,←neg_one_smul ℝ y,hiddenE_smul,neg_one_smul,sub_eq_add_neg]

theorem hiddenE_le_twice (x : Hidden3) : ‖hiddenE x‖ ≤ 2*‖x‖ := by
  have h1 : |x.1| ≤ ‖x‖ := norm_fst_le x
  have h2 : |x.2.1| ≤ ‖x‖ := (norm_fst_le x.2).trans (norm_snd_le x)
  have h3 : |x.2.2| ≤ ‖x‖ := (norm_snd_le x.2).trans (norm_snd_le x)
  have hh1 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hh2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hh3 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hiddenE_norm_sq]
  simp only [sq_abs] at hh1 hh2 hh3
  nlinarith only [hh1,hh2,hh3,sq_nonneg ‖x‖]

theorem inner_trans_terminal {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) {j : Fin 3} (hj : j ≠ 0) :
    ⟪b j,hiddenE (terminal η s)⟫ = 0 := by
  have haxis : axis = ‖axis‖ • b 0 := by
    rw [hb,unitAxis,smul_smul,mul_inv_cancel₀ axis_norm_pos.ne',one_smul]
  rw [terminal,ray,hiddenE_smul]
  change ⟪b j,(s/√η) • axis⟫ = 0
  rw [haxis,smul_smul,real_inner_smul_right,b.inner_eq_zero hj,mul_zero]

theorem chart_transverse_exact {η : ℝ} (hη : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (x : Box) (s : ℝ) :
    ⟪b 1,hiddenE ((chart η b x).2-terminal η s)⟫ = sideScale η * x.1*x.2.2.1 ∧
    ⟪b 2,hiddenE ((chart η b x).2-terminal η s)⟫ = sideScale η * x.1*x.2.2.2 := by
  rw [hiddenE_sub,chart_hidden hη hb]
  constructor
  · simp only [inner_sub_right,inner_add_right,real_inner_smul_right,
      inner_trans_terminal hb (show (1:Fin 3) ≠ 0 by decide),b.inner_eq_one,
      b.inner_eq_zero (show (1:Fin 3) ≠ 2 by decide),mul_zero,mul_one,zero_add,add_zero,sub_zero]
  · simp only [inner_sub_right,inner_add_right,real_inner_smul_right,
      inner_trans_terminal hb (show (2:Fin 3) ≠ 0 by decide),b.inner_eq_one,
      b.inner_eq_zero (show (2:Fin 3) ≠ 1 by decide),mul_zero,mul_one,zero_add,add_zero,sub_zero]

def transverseBound : ℝ := 12000000000000*(2*(L:ℝ)^2)/eps

theorem chart_transverse_bounded {η : ℝ} (hη : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) {x : Box} (hx : 0 < x.1) {s : ℝ}
    (hB : ‖(chart η b x).2-terminal η s‖ ≤ 6000000000000*(η*x.1)) :
    |x.2.2.1| ≤ transverseBound ∧ |x.2.2.2| ≤ transverseBound := by
  let p := hiddenE ((chart η b x).2-terminal η s)
  have hn : ‖p‖ ≤ 12000000000000*(η*x.1) := by
    have hh := hiddenE_le_twice ((chart η b x).2-terminal η s)
    dsimp only [p]
    linarith only [hh,hB]
  have hc : 0 < sideScale η*x.1 := mul_pos (side_pos hη) hx
  obtain ⟨h1,h2⟩ := chart_transverse_exact hη hb x s
  have ht (u : ℝ) (j : Fin 3) (hh : ⟪b j,p⟫ = sideScale η*x.1*u) :
      |u| ≤ transverseBound := by
    have hw := abs_real_inner_le_norm (b j) p
    rw [hh,abs_mul,abs_of_pos hc,b.norm_eq_one,one_mul] at hw
    have hw' := hw.trans hn
    have he : sideScale η*x.1*transverseBound = 12000000000000*(η*x.1) := by
      unfold sideScale transverseBound eps L
      ring
    rw [←he] at hw'
    exact le_of_mul_le_mul_left hw' hc
  exact ⟨ht _ 1 h1,ht _ 2 h2⟩

theorem trace_even_pos {η : ℝ} {S : State} (ht : Trace η S) (hp : 0 < a S) :
    ∀ n : ℕ, 0 < a (Z η (2*n) S) := by
  intro n
  induction n with
  | zero => exact hp
  | succ n ih =>
    have h0 : ¬0 < a (Z η (2*n+1) S) := fun h => ((trace_flip ht (2*n)).mp h) ih
    have h1 := (trace_flip ht (2*n+1)).mpr h0
    convert h1 using 3 <;> omega

theorem entry_survives_bounded_chart {η d δ R : ℝ} (hη : 0 < η) (hg : Guarded η d δ)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {S : State} (hS : S ∈ Entry η δ R) (n : ℕ) :
    let x := unchart η b (unpack (Z η (2*n) S))
    initial η b x = Z η (2*n) S ∧ 0 < x.1 ∧
      |x.2.2.1| ≤ transverseBound ∧ |x.2.2.2| ≤ transverseBound := by
  let S' := Z η (2*n) S
  let x := unchart η b (unpack S')
  have hp : 0 < a S' := trace_even_pos hS.1 hS.2.1 n
  have hh := chart_unchart hη b (x:=unpack S') hp
  change chart η b x = unpack S' at hh
  have hx : 0 < x.1 := by rw [←chart_fst η b x,hh];exact hp
  have hG := entry_spec hg hS
  have hB := (hG.2.2.2.2.1.2.2 (2*n)).2.2.1
  change initial η b x = S' ∧ 0 < x.1 ∧ _
  refine ⟨by unfold initial;rw [hh,MeasurableEquiv.symm_apply_apply],hx,?_⟩
  apply chart_transverse_bounded hη hb hx (s:=endpoint η S)
  rw [hh]
  change ‖u S'-terminal η (endpoint η S)‖ ≤ 6000000000000*(η*x.1)
  have hx' : x.1 = a S' := (chart_fst η b x).symm.trans (congrArg Prod.fst hh)
  change ‖u S'-terminal η (endpoint η S)‖ ≤ 6000000000000*(η*|a S'|) at hB
  simpa only [hx',abs_of_pos hp] using hB

#print axioms entry_survives_bounded_chart

theorem inner_axis_terminal {η s : ℝ} {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) :
    ⟪b 0,hiddenE (terminal η s)⟫ = longScale η*s := by
  have haxis : axis = ‖axis‖ • b 0 := by
    rw [hb,unitAxis,smul_smul,mul_inv_cancel₀ axis_norm_pos.ne',one_smul]
  rw [terminal,ray,hiddenE_smul]
  change ⟪b 0,(s/√η) • axis⟫ = _
  rw [haxis,smul_smul,real_inner_smul_right,b.inner_eq_one,mul_one]
  unfold longScale
  ring

theorem chart_longitudinal_exact {η : ℝ} (hη : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) (x : Box) (s : ℝ) :
    ⟪b 0,hiddenE ((chart η b x).2-terminal η s)⟫ = longScale η*(x.2.1-s) := by
  rw [hiddenE_sub,chart_hidden hη hb]
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,inner_axis_terminal hb,
    b.inner_eq_zero (show (0:Fin 3) ≠ 1 by decide), b.inner_eq_zero (show (0:Fin 3) ≠ 2 by decide),
    mul_zero,add_zero]
  ring

def longitudinalFactor (η : ℝ) : ℝ := 12000000000000*η/longScale η

theorem chart_longitudinal_bounded {η : ℝ} (hη : 0 < η) {b : OrthonormalBasis (Fin 3) ℝ E3}
    (hb : b 0 = unitAxis) {x : Box} {s : ℝ}
    (hB : ‖(chart η b x).2-terminal η s‖ ≤ 6000000000000*(η*x.1)) :
    |x.2.1-s| ≤ longitudinalFactor η*x.1 := by
  have hc := long_pos hη
  have hw := abs_real_inner_le_norm (b 0) (hiddenE ((chart η b x).2-terminal η s))
  rw [chart_longitudinal_exact hη hb x s,abs_mul,abs_of_pos hc,b.norm_eq_one,one_mul] at hw
  have hh : longScale η*|x.2.1-s| ≤ 12000000000000*(η*x.1) :=
    hw.trans ((hiddenE_le_twice _).trans (by linarith only [hB]))
  apply le_of_mul_le_mul_left _ hc
  convert hh using 1
  unfold longitudinalFactor
  field_simp

theorem entry_chart_longitudinal_bound {η d δ R : ℝ} (hη : 0 < η) (hg : Guarded η d δ)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {S : State} (hS : S ∈ Entry η δ R) (n : ℕ) :
    let x := unchart η b (unpack (Z η (2*n) S))
    |x.2.1-endpoint η S| ≤ longitudinalFactor η*x.1 := by
  let S' := Z η (2*n) S
  let x := unchart η b (unpack S')
  have hp : 0 < a S' := trace_even_pos hS.1 hS.2.1 n
  have hh : chart η b x = unpack S' := chart_unchart hη b hp
  have hx : x.1 = a S' := (chart_fst η b x).symm.trans (congrArg Prod.fst hh)
  have hG := entry_spec hg hS
  have hB := (hG.2.2.2.2.1.2.2 (2*n)).2.2.1
  change ‖u S'-terminal η (endpoint η S)‖ ≤ 6000000000000*(η*|a S'|) at hB
  apply chart_longitudinal_bounded hη hb
  rw [hh,hx]
  simpa only [abs_of_pos hp] using hB

theorem entry_chart_uniform_margin {η d δ R m : ℝ} (hη : 0 < η) (hg : Guarded η d δ)
    (hm : longitudinalFactor η*R ≤ m)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {S : State} (hS : S ∈ Entry η δ R) (n : ℕ) :
    let x := unchart η b (unpack (Z η (2*n) S))
    x.2.1 ∈ Icc (sLo-m) (sHi+m) := by
  let S' := Z η (2*n) S
  let x := unchart η b (unpack S')
  have ht : Trace η S := hS.1
  have hsI := compact_arc ht.1 ht.2.1.le ht.2.2.1
  have hG := (entry_spec hg hS).2.2.2.2.1
  have hm0 : |a S'| ≤ |a S| := by
    dsimp only [S']
    induction n with
    | zero => rfl
    | succ n ih =>
      have he := (hG.2.2 (2*n)).2.1
      apply he.trans
      exact (mul_le_of_le_one_left (abs_nonneg _) (by norm_num)).trans ih
  have hp : 0 < a S' := trace_even_pos ht hS.2.1 n
  have hh : chart η b x = unpack S' := chart_unchart hη b hp
  have hx : x.1 = a S' := (chart_fst η b x).symm.trans (congrArg Prod.fst hh)
  have hxR : x.1 < R := by
    rw [hx]
    exact (le_abs_self _).trans_lt (hm0.trans_lt (by rw [abs_of_pos hS.2.1]; exact hS.2.2.1))
  have hc : 0 ≤ longitudinalFactor η := by
    unfold longitudinalFactor
    have hh := long_pos hη
    positivity
  have hls : |x.2.1-endpoint η S| ≤ m :=
    (entry_chart_longitudinal_bound hη hg hb hS n).trans ((mul_le_mul_of_nonneg_left hxR.le hc).trans hm)
  change sLo-m ≤ x.2.1 ∧ x.2.1 ≤ sHi+m
  exact ⟨by linarith only [hsI.1,(abs_le.mp hls).1],by linarith only [hsI.2,(abs_le.mp hls).2]⟩

#print axioms entry_chart_uniform_margin

theorem entry_amplitude_pair_geom {η d δ R : ℝ} (hg : Guarded η d δ)
    {S : State} (hS : S ∈ Entry η δ R) (n : ℕ) :
    |a (Z η (2*n) S)| ≤ (1-1/10^9)^n * a S := by
  have hloc := (entry_spec hg hS).2.2.2.2.1
  induction n with
  | zero => simpa only [mul_zero,pow_zero,one_mul] using (le_of_eq (abs_of_pos hS.2.1))
  | succ n ih =>
    have ha := (hloc.2.2 (2*n)).2.1
    change |a (Z η (2*n+2) S)| ≤ _
    rw [pow_succ']
    have hb := mul_le_mul_of_nonneg_left ih (by norm_num : (0:ℝ) ≤ 1-1/10^9)
    exact ha.trans (hb.trans_eq (by ring))

theorem entry_longitudinal_tendsto {η d δ R : ℝ} (hη : 0 < η) (hg : Guarded η d δ)
    {b : OrthonormalBasis (Fin 3) ℝ E3} (hb : b 0 = unitAxis)
    {S : State} (hS : S ∈ Entry η δ R) :
    Tendsto (fun n : ℕ => (unchart η b (unpack (Z η (2*n) S))).2.1) atTop
      (𝓝 (endpoint η S)) := by
  have hlim : Tendsto (fun n : ℕ => longitudinalFactor η*((1-1/10^9)^n * a S)) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : 0 ≤ (1:ℝ)-1/10^9) (by norm_num)).mul_const (a S)).const_mul (longitudinalFactor η)
  have hbound (n : ℕ) : dist (unchart η b (unpack (Z η (2*n) S))).2.1 (endpoint η S) ≤
      longitudinalFactor η*((1-1/10^9)^n * a S) := by
    let x := unchart η b (unpack (Z η (2*n) S))
    have hp := trace_even_pos hS.1 hS.2.1 n
    have hh : chart η b x = unpack (Z η (2*n) S) := chart_unchart hη b hp
    have hx : x.1 = a (Z η (2*n) S) := (chart_fst η b x).symm.trans (congrArg Prod.fst hh)
    have hcoeff : 0 ≤ longitudinalFactor η := by
      unfold longitudinalFactor
      have hh := long_pos hη
      positivity
    rw [Real.dist_eq]
    exact (entry_chart_longitudinal_bound hη hg hb hS n).trans (mul_le_mul_of_nonneg_left
      (by rw [hx,←abs_of_pos hp]; exact entry_amplitude_pair_geom hg hS n) hcoeff)
  exact tendsto_iff_dist_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hlim (fun _ => dist_nonneg) hbound)

#print axioms entry_longitudinal_tendsto

end MAIS.CoinLine.ParityChart
