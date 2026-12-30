import KSFullSmoothEndpoint

namespace KSSmooth
open Complex KSSeed Filter Topology
open scoped Matrix ContDiff
noncomputable section

theorem vanished : ∀ᶠ z in 𝓝 (0:ℂ), splice z = 0 := by
  have a : Continuous (fun z : ℂ => 3*z.im) := by fun_prop
  have n : ∀ᶠ z in 𝓝 (0:ℂ), 3*z.im ∈ Set.Ioo (-1:ℝ) 1 :=
    a.continuousAt.eventually (isOpen_Ioo.eventually_mem (by simp [Set.mem_Ioo]))
  filter_upwards [n] with z hz
  have e : good 0 z := by
    have b := hz.2
    simpa only [good,Int.cast_zero,add_zero] using And.intro hz.1 (lt_trans b (by norm_num : (1:ℝ)<4))
  have k : weight 0 z=0 := by
    rw [weight,Real.smoothTransition.zero_of_nonpos]
    · simp
    simp only [Int.cast_zero,add_zero]
    exact sub_nonpos.mpr hz.2.le
  simp [expresses e,strip,k,ladderZero]

def scaleLog (L : LatticeMap) (q : ℤ) (x : Pair) :=
  q*((Real.pi:ℂ)*((L.matrix x).2.im:ℂ)^2-Real.pi*((L.matrix x).1.im:ℂ)^2)

def scaleGauge (L : LatticeMap) (p q : ℤ) (x : Pair) :=
  diag (Complex.exp (scaleLog L p x)) (Complex.exp (scaleLog L q x))

theorem exps (L : LatticeMap) (z : Pair) :
    Complex.exp (scaleLog L (-2) z)=(height (L.matrix z))⁻¹^2 ∧
    Complex.exp (scaleLog L 2 z)=(height (L.matrix z))^2 := by
  unfold scaleLog height weightBase
  rw [←Complex.exp_sub,←Complex.exp_neg,←Complex.exp_natCast_mul,←Complex.exp_natCast_mul]
  constructor <;> congr 1
  push_cast
  ring

theorem localGauge (L : LatticeMap) :
    gaugeV L =ᶠ[𝓝 (0:Pair)] scaleGauge L (-2) 2 := by
  have r : Continuous (fun x => ((doubled L).matrix x).2) :=
    continuous_snd.comp (doubled L).matrix.continuous
  have r' : Tendsto (fun x => ((doubled L).matrix x).2) (𝓝 (0:Pair)) (𝓝 0) := by
    simpa using (r.tendsto (0:Pair))
  have a : ∀ᶠ z in 𝓝 (0:Pair), splice ((doubled L).matrix z).2 = 0 := r'.eventually vanished
  filter_upwards [a] with z hz
  rw [gaugeV,scaleGauge,(exps L z).1,(exps L z).2,
    show smoothFrame ((doubled L).matrix z) = 1 by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [smoothFrame,hz],one_mul]

def imY (L : LatticeMap) : Pair →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.imCLM.comp
     ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (L.matrix.restrictScalars ℝ).toContinuousLinearMap))

def imX (L : LatticeMap) : Pair →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (Complex.imCLM.comp
     ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (L.matrix.restrictScalars ℝ).toContinuousLinearMap))

def radial (L : LatticeMap) (q : ℤ) (x u : Pair) :=
  q * (2*Real.pi:ℂ) * (imY L x*imY L u-imX L x*imX L u)

theorem logDerivative (L : LatticeMap) (q : ℤ) (x u : Pair) :
    fderiv ℝ (scaleLog L q) x u = radial L q x u := by
  have h := (((((imY L).hasFDerivAt (x:=x)).mul (imY L).hasFDerivAt).const_mul (Real.pi:ℂ)).sub
    ((((imX L).hasFDerivAt (x:=x)).mul (imX L).hasFDerivAt).const_mul (Real.pi:ℂ)))
  have m := (h.const_mul (q:ℂ)).fderiv
  unfold scaleLog
  simp only [pow_two]
  change fderiv ℝ (fun v => (q:ℂ) * (((Real.pi:ℂ) * (imY L v * imY L v)) -
     ((Real.pi:ℂ) * (imX L v * imX L v)))) x u = _
  simp only [Pi.mul_apply,Pi.sub_apply] at m
  rw [m]
  simp [radial]
  ring

end
end KSSmooth