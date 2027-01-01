import NodeDet

open Matrix
namespace NodeLift
variable {R ι : Type*} [CommRing R] [DecidableEq ι]

def move (e : R) (X H : Matrix ι ι R) (s : Finset ι) : Matrix ι ι R :=
  Matrix.of fun i j => X i j + if j ∈ s then e * H i j else 0

theorem move_scale (e : R) (he : e * e = 0) (X H : Matrix ι ι R)
    (s : Finset ι) (i j : ι) :
    e * move e X H s i j = e * X i j := by
  by_cases h : j ∈ s <;> simp [move,h,mul_add,← mul_assoc,he]

theorem move_insert (e : R) (X H : Matrix ι ι R) (j : ι) (s : Finset ι) :
    move e X H (insert j s) = (move e X H s).updateCol j
      ((fun i => X i j) + e • fun i => H i j) := by
  ext i k
  by_cases h : k = j <;> simp [move,h]

theorem move_same (e : R) (X H : Matrix ι ι R) (j : ι) (s : Finset ι)
    (hj : j ∉ s) :
    (move e X H s).updateCol j (fun i => X i j) = move e X H s := by
  ext i k
  by_cases h : k = j <;> simp [move,h,hj]

variable [Fintype ι]

theorem scale_step (e : R) (he : e*e = 0) (X H : Matrix ι ι R) (s : Finset ι)
    (j : ι) :
    e * ((move e X H s).updateCol j (fun i => H i j)).det =
      e * (X.adjugate * H) j j := by
  have h : (X.adjugate * H) j j = (X.updateCol j (fun i => H i j)).det := by
    rw [←cramer_apply,cramer_eq_adjugate_mulVec]
    rfl
  rw [h]
  refine scale_det _ _ _ fun i k => ?_
  by_cases u : k = j <;> simp [u,move_scale e he]

end NodeLift
