import KSFullCSDolbeault

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

variable {A : Forms N}

def Je (J : M ℝ) (i : C) := Jᵀ *ᵥ e i

def anti (a : smooth A) (J : M ℝ) (i : C) : AddMonoid.End (Sec N) where
  toFun f := nabla a (e i) f + weight Complex.I (nabla a (Je J i) f)
  map_zero' := by
    rw [map_zero,map_zero,zero_add]
    exact Subtype.ext (smul_zero _)
  map_add' f g := by rw [map_add,map_add,weightAdd,add_add_add_comm]

def partF (a : smooth A) (J : M ℝ) (i j : C) :=
  two a (e i) (e j) - two a (Je J i) (Je J j)

def partG (a : smooth A) (J : M ℝ) (i j : C) :=
  two a (Je J i) (e j) + two a (e i) (Je J j)

def mixed (a : smooth A) (J : M ℝ) (i j : C) :=
    partF a J i j + weight Complex.I (partG a J i j)

theorem antiAt (a : smooth A) (J : M ℝ) (i : C) (f : Sec N) :
    anti a J i f = nabla a (e i) f + weight Complex.I (nabla a (Je J i) f) := rfl

theorem antiCommutator (a : smooth A) (J : M ℝ) (i j : C) (f : Sec N) :
    anti a J i (anti a J j f) - anti a J j (anti a J i f) = mixed a J i j * f := by
  simp only [antiAt,map_add,nablaWeight,twiceI]
  simp only [mixed,partF,partG,add_mul,sub_mul,weightLeft,←realCommutator,weightAdd,weightSub]
  abel

theorem leibniz (a : smooth A) (J : M ℝ) (i : C) (g f : Sec N) :
    anti a J i (g*f) = anti a J i g * f +
      g * (deriv (e i) f + weight Complex.I (deriv (Je J i) f)) := by
  simp only [antiAt,nablaEval,derivMul,weightAdd,add_mul,mul_add,weightLeft,weightRight,mul_assoc]
  abel

theorem unitGauge (a : smooth A) (J : M ℝ) (i : C) (f : Sec N) :
    anti a J i f = anti a J i 1 * f +
      (deriv (e i) f + weight Complex.I (deriv (Je J i) f)) := by
  simpa only [one_mul] using leibniz a J i 1 f

end
end KSChern
