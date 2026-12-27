module

public import TenB.Neg

/-! The two signs are evaluated on full ordered programs with separate twelfth-degree slots. -/
@[expose] public section
namespace MultiplicationBudget.TenB
open OrderedB Polynomial Rank32
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 48000
set_option Elab.async false

variable {R : Type} [CommRing R]

def formula (z : Slots R) (x : R) :=
  let a := x*x
  let b := (a+z 0*x)*(a+0*x)
  let c := (b+z 2*x+(z 1+1)*a)*(b+z 3*x+z 1*a)
  let d := (b+z 7*x+z 8*a)*(c+z 4*x+z 5*a+z 6*b)
  let e := (c+z 13*x+z 14*a+z 15*b)*(d+z 9*x+z 10*a+z 11*b+z 12*c)
  let f := (d+z 21*x+z 22*a+z 23*b+z 24*c)*(e+z 16*x+z 17*a+z 18*b+z 19*c+z 20*d)
  z 25+z 26*x+z 27*a+z 28*b+z 29*c+z 30*d+z 31*e+z 32*f

lemma raw_formula (z : Slots R) : raw z = formula (C ∘ z) X := rfl

lemma formula_flip (z : Slots R) (x : R) : formula (flip z) x = formula z (-x) := by
  have e0 : flip z 0 = -z 0 := rfl
  have e1 : flip z 1 = z 1 := rfl
  have e2 : flip z 2 = -z 2 := rfl
  have e3 : flip z 3 = -z 3 := rfl
  have e4 : flip z 4 = -z 4 := rfl
  have e5 : flip z 5 = z 5 := rfl
  have e6 : flip z 6 = z 6 := rfl
  have e7 : flip z 7 = -z 7 := rfl
  have e8 : flip z 8 = z 8 := rfl
  have e9 : flip z 9 = -z 9 := rfl
  have e10 : flip z 10 = z 10 := rfl
  have e11 : flip z 11 = z 11 := rfl
  have e12 : flip z 12 = z 12 := rfl
  have e13 : flip z 13 = -z 13 := rfl
  have e14 : flip z 14 = z 14 := rfl
  have e15 : flip z 15 = z 15 := rfl
  have e16 : flip z 16 = -z 16 := rfl
  have e17 : flip z 17 = z 17 := rfl
  have e18 : flip z 18 = z 18 := rfl
  have e19 : flip z 19 = z 19 := rfl
  have e20 : flip z 20 = z 20 := rfl
  have e21 : flip z 21 = -z 21 := rfl
  have e22 : flip z 22 = z 22 := rfl
  have e23 : flip z 23 = z 23 := rfl
  have e24 : flip z 24 = z 24 := rfl
  have e25 : flip z 25 = z 25 := rfl
  have e26 : flip z 26 = -z 26 := rfl
  have e27 : flip z 27 = z 27 := rfl
  have e28 : flip z 28 = z 28 := rfl
  have e29 : flip z 29 = z 29 := rfl
  have e30 : flip z 30 = z 30 := rfl
  have e31 : flip z 31 = z 31 := rfl
  have e32 : flip z 32 = z 32 := rfl
  simp only [formula,zero_mul,mul_neg,neg_mul,neg_neg,neg_zero,e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15,e16,e17,e18,e19,e20,e21,e22,e23,e24,e25,e26,e27,e28,e29,e30,e31,e32]

lemma raw_flip (z : Slots R) : raw (flip z) = (raw z).comp (-X) := by
  have he : C ∘ flip z = flip (C ∘ z) := by
    funext i
    fin_cases i <;> first | rfl | exact map_neg C _
  rw [raw_formula,raw_formula,he,formula_flip]
  simp only [formula,Function.comp_apply,add_comp,mul_comp,C_comp,X_comp,one_comp,zero_comp]

theorem outputs_flip (z : Slots R) : vec (raw (flip z)) = reflectY (vec (raw z)) := by
  funext i
  rw [vec,raw_flip,coeff_neg]
  rfl

end
end MultiplicationBudget.TenB
