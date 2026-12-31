import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Basic

namespace PFPeriod

/-- Nonnegative rows of the symmetric trinomial array. -/
def tri : ℕ → ℕ → ℕ
| 0, j => if j=0 then 1 else 0
| n+1, 0 => tri n 0 + 2*tri n 1
| n+1, j+1 => tri n j + tri n (j+1) + tri n (j+2)

/-- Walks that stay nonnegative and never take a flat step at level zero. -/
def path : ℕ → ℕ → ℕ
| 0, j => if j=0 then 1 else 0
| n+1, 0 => path n 1
| n+1, j+1 => path n j + path n (j+1) + path n (j+2)

theorem riordan (n j : ℕ) : tri n j = path n j + tri n (j+1) := by
  induction n generalizing j with
  | zero => simp [tri,path]
  | succ n ih =>
    cases j with
    | zero =>
      simp only [tri,path]
      change tri n 0 + 2*tri n 1 = path n 1 + (tri n 0+tri n 1+tri n 2)
      have a : tri n 1=path n 1+tri n 2 := ih 1
      omega
    | succ j =>
      simp only [tri,path]
      have a := ih j
      have b := ih (j+1)
      have c := ih (j+2)
      rw [show j+1+2=j+2+1 by omega]
      omega

def splitRank (n : ℕ) : ℕ := tri n 0-tri n 1

theorem rankCount (n : ℕ) : splitRank n = path n 0 := by
  unfold splitRank
  rw [riordan n 0]
  exact Nat.add_sub_cancel _ _

theorem firstValues :
    (splitRank 0,splitRank 1,splitRank 2,splitRank 3,splitRank 4,splitRank 5) =
    (1,0,1,1,3,6) := by
  simp only [rankCount]
  decide +kernel

theorem complement {a d k j : ℕ} (hj : j ≤ k)
    (low : d^j ∣ a) (high : d^(k-j) ∣ a) : d^((k+1)/2) ∣ a := by
  by_cases h : (k+1)/2 ≤ j
  · exact (Nat.pow_dvd_pow d h).trans low
  · exact (Nat.pow_dvd_pow d (show (k+1)/2 ≤ k-j by omega)).trans high

theorem parityCost {k evenEdges mixed : ℕ}
    (shape : k=2*evenEdges+mixed) (one : mixed ≤ 1) :
    evenEdges+mixed=(k+1)/2 := by omega

section
variable {R : Type} [CommRing R]

def bracket (a b c d : R) := a*d-b*c

theorem plucker (a b c d e f g h : R) :
    bracket a b c d * bracket e f g h =
    bracket a b e f * bracket c d g h - bracket a b g h * bracket c d e f := by
  unfold bracket
  ring

theorem squareFreePair (u v x y z w r s : R) (su : u^2=0) (sv : v^2=0) :
    (r*u+s*v)*(r*u-s*v)=0 ∧
    (r*u-s*v)*(x+r*y*u)*(z+s*w*v) =
      (r*u-s*v)*x*z + (r*s*bracket x y z w)*(u*v) := by
  constructor
  · calc
      _ = r^2*u^2-s^2*v^2 := by ring
      _ = 0 := by rw [su,sv];ring
  · calc
      _ = (r*u-s*v)*x*z+(r*s*bracket x y z w)*(u*v)+
             r^2*y*(z+s*w*v)*u^2 - s^2*w*(x+r*y*u)*v^2 := by
          unfold bracket
          ring
      _ = _ := by rw [su,sv];ring

theorem sameWeight (u v x y z w d : R) (su : u^2=0) (sv : v^2=0) :
    (d*u+d*v)*(u-v)=0 ∧
    (u-v)*(x+d*y*u)*(z+d*w*v) =
      (u-v)*x*z + (d*bracket x y z w)*(u*v) := by
  constructor
  · calc
      _ = d*(u^2-v^2) := by ring
      _ = 0 := by rw [su,sv];ring
  · calc
      _ = (u-v)*x*z+(d*bracket x y z w)*(u*v)+
             d*y*(z+d*w*v)*u^2-d*w*(x+d*y*u)*v^2 := by
          unfold bracket
          ring
      _ = _ := by rw [su,sv];ring

theorem primitiveProduct (h k x y : R) (a : h*x=0) (b : k*y=0) :
    (h+k)*(x*y)=0 := by
  calc
    _ = (h*x)*y+x*(k*y) := by ring
    _ = _ := by rw [a,b];ring

end
end PFPeriod
