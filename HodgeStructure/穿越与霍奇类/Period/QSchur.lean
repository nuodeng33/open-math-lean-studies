import QBlock

noncomputable section
open Matrix Equiv
namespace MixedPeriods

abbrev Grid (ι : Type) := ι → ι → Tile
def flatQ {ι : Type} (A : Grid ι) : Matrix (ι × Two) (ι × Two) ℂ :=
  Matrix.of fun i j => A i.1 j.1 i.2 j.2

variable {ι : Type}

def cut : (Two ⊕ (ι × Two)) ≃ (Option ι × Two) where
  toFun
    | .inl i => (none,i)
    | .inr (k,i) => (some k,i)
  invFun
    | (none,i) => .inl i
    | (some k,i) => .inr (k,i)
  left_inv := by rintro (i|⟨k,i⟩) <;> rfl
  right_inv := by rintro ⟨(_|k),i⟩ <;> rfl

def arm (A : Grid (Option ι)) : Matrix Two (ι × Two) ℂ :=
  Matrix.of fun i j => A none (some j.1) i j.2

def leg (A : Grid (Option ι)) : Matrix (ι × Two) Two ℂ :=
  Matrix.of fun i j => A (some i.1) none i.2 j

def small (A : Grid (Option ι)) : Grid ι :=
  fun i j => A (some i) (some j)

def stepQ (A : Grid (Option ι)) : Grid ι :=
  fun i j => small A i j - A (some i) none * (A none none)⁻¹ * A none (some j)

theorem cut_eq (A : Grid (Option ι)) :
    (flatQ A).submatrix cut cut =
      fromBlocks (A none none) (arm A) (leg A) (flatQ (small A)) := by
  ext i j
  cases i <;> cases j <;> rfl

theorem step_eq (A : Grid (Option ι)) :
    flatQ (stepQ A) = flatQ (small A) - leg A * (A none none)⁻¹ * arm A := by
  apply Matrix.ext
  rintro ⟨i,r⟩ ⟨j,s⟩
  simp [flatQ,stepQ,Matrix.mul_apply,leg,arm]

theorem step_shape {A : Grid (Option ι)} (h : ∀ i j, Shape (A i j)) :
    ∀ i j, Shape (stepQ A i j) :=
  fun _ _ => shapeSub (h _ _) (shapeMul (shapeMul (h _ _) (shapeInv (h _ _))) (h _ _))

variable [Fintype ι] [DecidableEq ι]

theorem factorQ {A : Grid (Option ι)} (h : ∀ i j, Shape (A i j)) (hn : A none none ≠ 0) :
    det (flatQ A) = det (A none none) * det (flatQ (stepQ A)) := by
  let : Invertible (A none none).det := invertibleOfNonzero (tileNZ (h _ _) hn)
  let := Matrix.invertibleOfDetInvertible (A none none)
  rw [← Matrix.det_submatrix_equiv_self cut,cut_eq,det_fromBlocks₁₁,
    Matrix.invOf_eq_nonsing_inv,step_eq]

theorem permQ (A : Grid ι) (s : Perm ι) :
    det (flatQ fun i j => A i (s j)) = det (flatQ A) := by
  let τ := Equiv.prodCongrLeft (fun (_ : Two) => s)
  have ht : Perm.sign τ = 1 := by
    rw [Perm.sign_prodCongrLeft, Fin.prod_univ_two]
    exact Int.units_mul_self _
  change ((flatQ A).submatrix id τ).det = _
  rw [Matrix.det_permute',ht]
  simp

end MixedPeriods
