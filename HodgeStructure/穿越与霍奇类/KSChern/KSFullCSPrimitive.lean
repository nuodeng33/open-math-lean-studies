import KSFullCSColor

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

open KSEnergy

def forms (A : Forms N) (x : V) (i : Colour N) : M ℝ :=
  Matrix.of fun j k => component i (field A (e j) (e k) x)

theorem entry (A : Forms N) (x : V) (i : Colour N) (j k : C) :
    forms A x i j k = component i (field A (e j) (e k) x) := rfl

theorem skewForms (A : Forms N) (x : V) (i : Colour N) : (forms A x i)ᵀ = -forms A x i := by
  ext a b
  rw [Matrix.transpose_apply,Matrix.neg_apply,entry,entry,skewField A (e b) (e a),
    Pi.neg_apply,map_neg]

variable {A : Forms N}

theorem componentRead (a : smooth A) (u v x : V) (i : Colour N) :
    read₂ (forms A x i) u v = component i (field A u v x) := by
  rw [coordinates a]
  simp only [read₂,Matrix.mulVec,dotProduct,mul_sum,map_sum,map_smul,smul_eq_mul,entry]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem fullRead (a : smooth A) (k : skew A) (x u v w z : V) :
    read₄ (uSquare (forms A x)) u v w z = half A x u v w z := by
  have p := read₄_sum (fun i => sq4 (forms A x i)) (fun _ => (1:ℝ)) u v w z
  simp only [one_mul] at p
  change read₄ (uSquare (forms A x)) u v w z = _ at p
  rw [p]
  simp only [read₄_square,componentRead a,sum_add_distrib,sum_sub_distrib,
      pairComponents _ _ (fieldSkew a k _ _ _),half]

theorem standard (i : C) : lattice (unitCoord i) = e i := by
  funext j
  by_cases q : i=j <;> simp [lattice,unitCoord,e,q,Ne.symm]

theorem value (a : smooth A) (k : skew A) (x : V) (i j m n : C) :
    uSquare (forms A x) i j m n = half A x (e i) (e j) (e m) (e n) := by
  rw [←onCoordinates (uSquare (forms A x)) i j m n,standard,standard,standard,standard,fullRead a k]

end
end KSChern
