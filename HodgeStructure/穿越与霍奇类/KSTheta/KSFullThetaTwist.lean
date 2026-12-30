import KSFullThetaDouble

namespace KSSeed.LatticeMap
open Complex
open scoped Matrix Manifold ContDiff
noncomputable section

variable (L : LatticeMap)

def twist (a : Period) (x : Pair) := (L.factor a x)⁻¹ ^ 2 • (doubled L).pull a x

theorem detPull (a : Period) (x : Pair) : (L.pull a x).det = L.factor a x := by
  simp [pull,step,factor,Matrix.det_fin_two]

theorem detOne (a : Period) (x : Pair) : (L.twist a x).det = 1 := by
  rw [twist,Matrix.det_smul,detPull,determinantLine]
  simp only [Fintype.card_fin,←pow_mul,inv_pow]
  exact inv_mul_cancel₀ (pow_ne_zero 4 (L.diagUnit a x))

theorem twistZero (x : Pair) : L.twist 0 x = 1 := by
  have a : L.factor 0 x = 1 := by rw [←L.detPull,L.pullZero,Matrix.det_one]
  rw [twist,a,inv_one,one_pow,one_smul,pullZero]

theorem twistLaw (a b : Period) (x : Pair) :
    L.twist (a+b) x = L.twist a (x+displacement b) * L.twist b x := by
  rw [twist,twist,twist,pullPlus,L.cocycle,mul_inv,mul_pow,smul_mul_assoc,mul_smul_comm,
      smul_smul]

theorem firstLine (a : Period) (x : Pair) (w : ℂ) :
    L.twist a x *ᵥ ![w,0] = ![(L.factor a x)⁻¹^2*w,0] := by
  rw [twist,Matrix.smul_mulVec,fixes]
  funext i
  fin_cases i <;> simp

theorem lastLine (a : Period) (x : Pair) (w : Column) :
    (L.twist a x *ᵥ w) 1 = (L.factor a x)^2*w 1 := by
  rw [twist,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,mulDiag,determinantLine]
  field_simp [L.diagUnit]

theorem twistSimple {g : Pair → R2} (h : ∀ i j, Differentiable ℂ (fun x => g x i j))
    (e : ∀ a x, g (x+displacement a) * L.twist a x = L.twist a x * g x) :
    ∃ c : ℂ, ∀ x, g x = c • (1:R2) := by
  apply (doubled L).simple
  refine ⟨h,?_⟩
  intro a x
  have k := e a x
  rw [twist,mul_smul_comm,smul_mul_assoc] at k
  exact smul_right_injective _ (pow_ne_zero 2 (inv_ne_zero (L.diagUnit a x))) k

theorem twistNoSection {f : Pair → Column} (h : ∀ i, Differentiable ℂ (fun x => f x i))
    (s : ∀ x, f x 1 = 1) (e : ∀ a x,
      L.twist a x *ᵥ f x = L.factor a x ^ 2 • f (x+displacement a)) : False := by
  apply (doubled L).noSection
  refine ⟨h,s,?_⟩
  intro a x
  rw [determinantLine]
  have k := e a x
  rw [twist,Matrix.smul_mulVec,inv_pow] at k
  rw [show (L.factor a x)^4 = (L.factor a x)^2 * (L.factor a x)^2 by ring,mul_smul,
    ←k,smul_inv_smul₀ (pow_ne_zero _ (L.diagUnit a x))]

end
end KSSeed.LatticeMap
