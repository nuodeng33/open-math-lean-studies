import KSFullDeckMatrix

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal KSCov
open scoped Kronecker

structure Frame (J : Type) [Fintype J] [DecidableEq J] where
  D : Γ → V → Change J ℂ
  analytic : ∀ a, reg (fun z => (D a z).A)
  unit : ∀ z, (D 0 z).A = 1
  add : ∀ a b z, (D (a+b) z).A = (D b (shift a z)).A * (D a z).A

namespace Frame

variable {J : Type} [Fintype J] [DecidableEq J] (T P : Frame J)

theorem backward (a : Γ) (z : V) :
    (T.D a z).B = (T.D (-a) (shift a z)).A := by
  have h := T.add a (-a) z
  rw [add_neg_cancel,T.unit] at h
  calc
    _ = 1 * (T.D a z).B := (one_mul _).symm
    _ = _ := by rw [h,mul_assoc,Change.right,mul_one]

theorem reversed (a : Γ) : reg (fun z => (T.D a z).B) := by
  simp_rw [T.backward]
  exact pre (T.analytic (-a)) (shiftAnalytic a)

theorem zero (z : V) : (T.D 0 z).B = 1 := by rw [T.backward,neg_zero,T.unit]

theorem advance (a b : Γ) (z : V) :
    (T.D (a+b) z).B = (T.D a z).B * (T.D b (shift a z)).B := by
  have p : (T.D (a+b) z).A * ((T.D a z).B*(T.D b (shift a z)).B) = 1 := by
    rw [T.add,←mul_assoc,mul_assoc (T.D b _).A,Change.right,mul_one,Change.right]
  calc
    _ = (T.D (a+b) z).B * 1 := (mul_one _).symm
    _ = _ := by rw [←p,←mul_assoc,Change.left,one_mul]

def cross : Frame (J × J) where
  D a z := Change.cross (T.D a z) (P.D a z)
  analytic a := tensor (T.analytic a) (P.analytic a)
  unit := by intro z;simp only [Change.cross,T.unit,P.unit,Matrix.one_kronecker_one]
  add := by
    intro a b z
    simp only [Change.cross,T.add,P.add,Matrix.mul_kronecker_mul]

def pair : System (PairBox J ℂ) where
  U a z := Change.hom (T.D a z) (P.D a z)
  varies a m := mult (mult (T.analytic a) (const m)) (P.reversed a)
  unit := by intro z m;rw [Change.value,T.unit,P.zero,one_mul,mul_one]
  comp := by
    intro a b z m
    rw [Change.value,Change.value,Change.value,T.add,P.advance]
    simp only [mul_assoc]

end Frame

end
end KSDeck