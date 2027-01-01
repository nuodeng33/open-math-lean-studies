import OFRead

namespace OddFlags

variable {A : Type} [CommRing A]

def pair (a b : A) : Mat A := !![0,a;b,0]
def diag (a b : A) : Mat A := !![a,0;0,b]
def cusp (x : A) : Mat A := diag x (-x)

def edge (Y Z P Q X W : Mat A) : Prop :=
  Z*P = P*Y ∧ Y*Q = -(Q*Z) ∧ Q*P = X ∧ P*Q = W

theorem left (a b x : A) :
    edge (pair (x*a) b) (pair a (x*b)) (diag 1 x) (diag x (-1))
      (cusp x) (cusp x) := by
  unfold edge
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pair,diag,cusp,mul_comm]

theorem right (a b x : A) :
    edge (pair a (x*b)) (pair (x*a) b) (diag x 1) (diag (-1) x)
      (-(cusp x)) (-(cusp x)) := by
  unfold edge
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pair,diag,cusp,mul_comm]

theorem middle (a x : A) :
    edge (pair (x*a) a) (pair (x*a) a) (pair x 1) (pair x (-1))
      (cusp x) (-(cusp x)) := by
  unfold edge
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pair,diag,cusp,mul_comm]

theorem ends (a x : A) :
    pair a x * pair 1 0 - pair 1 0 * pair a x = -(cusp x) ∧
    jump (pair a x * pair 1 0) = x ∧ jump (cusp x) = 0 := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [pair,cusp,diag]
  · simp [pair,jump]
  · simp [cusp,diag,jump]

theorem stencil (a b x : A) :
    edge (pair (x*a) b) (pair a (x*b)) (diag 1 x) (diag x (-1))
      (cusp x) (cusp x) ∧
    edge (pair a (x*b)) (pair (x*a) b) (diag x 1) (diag (-1) x)
      (-(cusp x)) (-(cusp x)) ∧
    edge (pair (x*a) a) (pair (x*a) a) (pair x 1) (pair x (-1))
      (cusp x) (-(cusp x)) ∧
    pair a x * pair 1 0 - pair 1 0 * pair a x = -(cusp x) ∧
    jump (pair a x * pair 1 0) = x ∧ jump (cusp x) = 0 :=
  ⟨left a b x, right a b x, middle a x, ends a x⟩

end OddFlags
