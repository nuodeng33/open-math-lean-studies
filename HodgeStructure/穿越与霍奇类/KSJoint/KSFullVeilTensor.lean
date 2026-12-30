import KSFullVeilAutomorphy

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

def originalRow (j : Bool) (u : Input) :=
  (KSSeed.before j).pull (indexLambda u.1) (lambda u.2)

def raw (j b : Bool) (u : Input) :=
  if b then (originalRow j u)⁻¹ᵀ else originalRow j u

theorem initial (j : Bool) (a : Period) (x : Pair) :
    (mid j).twist a x = Complex.exp (phase j (a,x)) • originalRow j (a,x) := by
  rw [phaseExp,LatticeMap.twist,pullAct]
  rfl

theorem invert (j : Bool) (u : Input) : IsUnit (originalRow j u).det := by
  rw [originalRow,LatticeMap.detPull,isUnit_iff_ne_zero]
  exact LatticeMap.diagUnit _ _ _

theorem lineTwist (j b : Bool) (u : Input) :
    KSOuter.block (mid j) b u.1 u.2 = Complex.exp (turn b (phase j u)) • raw j b u := by
  rcases u with ⟨a,x⟩
  cases b
  · exact initial _ _ _
  let : Invertible (Complex.exp (phase j (a,x))) :=
    invertibleOfNonzero (Complex.exp_ne_zero _)
  rw [KSOuter.block,isDual,initial,Matrix.inv_smul _ _ (invert _ _),Matrix.transpose_smul,
      invOf_eq_inv]
  simp [turn,raw,Complex.exp_neg]

theorem tensorAction {I : Type*} [Fintype I] (T : I → R2) (f : I → ℂ) :
    tensor (fun i => f i • T i) = (∏ i, f i) • tensor T := by
  ext a b
  simp only [tensor,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,prod_mul_distrib]

def tensorRows (s t : Vertex) (a : Net) (x : Whole) :=
  tensor (fun i => raw (KSHeight.species s t i) (handed s t i) (combined s t a x i))

theorem slotFormula (s t : Vertex) (a : Net) (x : Whole) (i : KSHeight.Joint s t) :
    (KSHeight.factors s t 0 i).transport a x = Complex.exp (exponent s t a x i) •
      raw (KSHeight.species s t i) (handed s t i) (combined s t a x i) := by
  have h : jointSeeds s t i = mid (KSHeight.species s t i) := by
    cases i <;> rfl
  rw [Slot.transport,Slot.value]
  change KSOuter.block (jointSeeds s t i) (handed s t i) (combined s t a x i).1
      ((combined s t a x i).2+0) = _
  rw [h,add_zero,lineTwist]
  rfl

theorem allSlots (s t : Vertex) (a : Net) (x : Whole) :
    transition (KSHeight.factors s t 0) a x =
      (∏ i, Complex.exp (exponent s t a x i)) • tensorRows s t a x := by
  simp only [transition,slotFormula,tensorAction,tensorRows]

theorem chartEquality (s t : Vertex) (w x : Whole) (a : Net)
    (p : (pair s t).admissible a) (h : (pair s t).onSupport w x) :
    Atlas.total (KSHeight.factors s t 0) (twist s t w) a x =
      multiplier.value a x • tensorRows s t a x := by
  rw [Atlas.total,allSlots,smul_smul,optical s t w x a p h]
  rfl

end
end KSVeil