import KSFullVeilCharacter

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

theorem singleLaw (j b : Bool) (a c : Period) (x : Pair) :
    Complex.exp (turn b (phase j (a+c,x))) =
      Complex.exp (turn b (phase j (a,x+displacement c))) *
      Complex.exp (turn b (phase j (c,x))) := by
  cases b <;> simp [turn,Complex.exp_neg,phaseExp,LatticeMap.cocycle,mul_pow,mul_comm]

theorem singleZero (j b : Bool) (x : Pair) :
    Complex.exp (turn b (phase j (0,x))) = 1 := by
  cases b <;> simp [turn,phase,KSDegree.normLog,KSDegree.phaseLog]

theorem atJoint (s t : Vertex) (i : KSHeight.Joint s t) (a c : Net) (x : Whole) :
    Complex.exp (exponent s t (a+c) x i) =
      Complex.exp (exponent s t a (x+embed c) i) *
        Complex.exp (exponent s t c x i) := by
  let r := (pair s t).label i
  let M := (pair s t).chart.rows
  have p := singleLaw (KSHeight.species s t i) (handed s t i) (latticeRows M a r)
    (latticeRows M c r) (applyRows M x r)
  simp only [exponent,combined,map_add,onLattice,Pi.add_apply,embed]
  exact p

theorem jointZero (s t : Vertex) (x : Whole) (i : KSHeight.Joint s t) :
    Complex.exp (exponent s t 0 x i) = 1 := by
  simp only [exponent,combined,map_zero,Pi.zero_apply,singleZero]

theorem singleCont (j b : Bool) (a : Period) :
    ContDiff ℂ ω (fun x => Complex.exp (turn b (phase j (a,x)))) := by
  cases b <;> simp only [turn,ite_true,ite_false,Bool.false_eq_true,phase,KSDegree.normLog,
     KSDegree.phaseLog] <;> fun_prop

theorem jointCont (s t : Vertex) (a : Net) (i : KSHeight.Joint s t) :
    ContDiff ℂ ω (fun x => Complex.exp (exponent s t a x i)) :=
  (singleCont (KSHeight.species s t i) (handed s t i)
    (latticeRows (pair s t).chart.rows a ((pair s t).label i))).comp
      (line ((pair s t).chart.rows ((pair s t).label i))).contDiff

theorem expanded (a : Net) (x : Whole) :
    Complex.exp (original a x) = ∏ i, Complex.exp (exponent 0 0 a x i) := by
  rw [←Complex.exp_sum,separated]
  rfl

def multiplier : Atlas.Multiplier Atlas.Eight where
  value a x := Complex.exp (original a x)
  nonzero _ _ := Complex.exp_ne_zero _
  zero x := by simp only [expanded,jointZero,prod_const_one]
  product a c x := by simp only [expanded,atJoint,prod_mul_distrib]
  entire a := by
    simp_rw [expanded]
    exact contDiff_prod fun i _ => jointCont _ _ a i

end
end KSVeil