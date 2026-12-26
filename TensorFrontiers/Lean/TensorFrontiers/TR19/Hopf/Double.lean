module

public import TensorFrontiers.TR19.Hopf.Pair
public import Mathlib.Data.Matrix.Mul

/-! The three characters for the two independent kernel vectors in dimension six. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Hopf

open Borsuk

open scoped Matrix

def liftFive (y : Point 5) : Point 6 := Fin.cases 0 y

theorem liftFive_neg (y : Point 5) : liftFive (-y) = -liftFive y := by
  funext i
  cases i using Fin.cases <;> simp [liftFive]

theorem liftFive_ne {y : Point 5} (h : y ≠ 0) : liftFive y ≠ 0 := by
  intro he
  apply h
  funext i
  exact congrFun he i.succ

theorem liftFive_cont : Continuous liftFive := by
  apply continuous_pi
  intro i
  cases i using Fin.cases
  · exact continuous_const
  exact continuous_apply _

def doubleRule (i : Fin 13) : Character :=
  if i.val < 6 then (true,true,false)
  else if i.val < 12 then (true,false,true)
  else (false,true,true)

set_option maxHeartbeats 1400000 in
theorem doubleCoefficient : coeff (List.ofFn doubleRule) 4 4 5 = true := by decide +kernel

variable (f : Point 5 → Point 6 → Point 6)

def doubleOutput (x y : Point 5) (z : Point 6) (i : Fin 13) : ℝ :=
  if h : i.val < 6 then f x (liftFive y) ⟨i.val,h⟩
  else if h : i.val < 12 then f x z ⟨i.val-6,by omega⟩
  else liftFive y ⬝ᵥ z

theorem doubleContinuous (hc : Continuous (Function.uncurry f)) :
    Continuous (fun u : Domain 5 5 6 => doubleOutput f u.1 u.2.1 u.2.2) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val < 6
  · simp only [doubleOutput,hi,dite_true]
    exact (continuous_apply _).comp (hc.comp
      (continuous_fst.prodMk (liftFive_cont.comp continuous_snd.fst)))
  by_cases hj : i.val < 12
  · simp only [doubleOutput,hi,hj,dite_false,dite_true]
    exact (continuous_apply _).comp (hc.comp
      (continuous_fst.prodMk continuous_snd.snd))
  simp only [doubleOutput,hi,hj,dite_false,dotProduct]
  apply continuous_finsetSum
  intro j _
  exact ((continuous_apply j).comp (liftFive_cont.comp continuous_snd.fst)).mul
    ((continuous_apply j).comp continuous_snd.snd)

theorem double_zero (hc : Continuous (Function.uncurry f))
    (hx : ∀ x y, f (-x) y = -f x y) (hy : ∀ x y, f x (-y) = -f x y) :
    ∃ x y z, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ y ⬝ᵥ z = 0 ∧ f x y = 0 ∧ f x z = 0 := by
  have hu : ∀ x y z i, doubleOutput f (-x) y z i =
      if (doubleRule i).1 then -doubleOutput f x y z i else doubleOutput f x y z i := by
    intro x y z i
    by_cases h : i.val < 6
    · simp [doubleOutput,doubleRule,h,hx]
    by_cases h' : i.val < 12 <;> simp [doubleOutput,doubleRule,h,h',hx]
  have hv : ∀ x y z i, doubleOutput f x (-y) z i =
      if (doubleRule i).2.1 then -doubleOutput f x y z i else doubleOutput f x y z i := by
    intro x y z i
    by_cases h : i.val < 6
    · simp [doubleOutput,doubleRule,h,liftFive_neg,hy]
    by_cases h' : i.val < 12
    · simp [doubleOutput,doubleRule,h,h']
    simp [doubleOutput,doubleRule,h,h',liftFive_neg]
  have hw : ∀ x y z i, doubleOutput f x y (-z) i =
      if (doubleRule i).2.2 then -doubleOutput f x y z i else doubleOutput f x y z i := by
    intro x y z i
    by_cases h : i.val < 6
    · simp [doubleOutput,doubleRule,h]
    by_cases h' : i.val < 12 <;> simp [doubleOutput,doubleRule,h,h',hy]
  obtain ⟨x,y,z,hn,hm,ho,h⟩ := mixed_zero (by decide : 0 < 5) (by decide : 0 < 5)
    (by decide : 0 < 6) doubleRule (by decide) doubleCoefficient
    (doubleOutput f) (doubleContinuous f hc) hu hv hw
  refine ⟨x,liftFive y,z,hn,liftFive_ne hm,ho,congrFun h 12,?_,?_⟩
  · funext i
    have he := congrFun h (⟨i.val,by omega⟩ : Fin 13)
    simpa [doubleOutput,i.isLt] using he
  funext i
  have he := congrFun h (⟨i.val+6,by omega⟩ : Fin 13)
  simpa [doubleOutput,show ¬i.val+6 < 6 by omega,show i.val+6 < 12 by omega] using he

end TensorFrontiers.TR19.Hopf
