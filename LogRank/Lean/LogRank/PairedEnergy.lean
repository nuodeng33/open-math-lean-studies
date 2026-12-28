module

public import LogRank.SquareCoupling

/-! A common feature representation with two different energies
yields a coupling inequality against any family of short tests. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real

def size (A : Matrix J I ℝ) := (Aᵀ*A).trace
def squareAt (p : X → ℝ) (K : Matrix X X ℝ) :=
  Matrix.of (fun x y => √(p x) * √(p y) * K x y)

def collect (p : X → ℝ) (U : X → Matrix J I ℝ) : Matrix J (I × X) ℝ :=
  Matrix.of (fun j z => √(p z.2) * U z.2 j z.1)

def expected (p : X → ℝ) (U : X → Matrix J I ℝ) := ∑ x, p x * size (U x)

omit [Fintype X] in
theorem square_at (p : X → ℝ) (K : Matrix X X ℝ) (hp : ∀ x, 0 ≤ p x)
    (hk : ∀ x, K x x = 1) (x) : squareAt p K x x = p x := by
  rw [squareAt,Matrix.of_apply,hk,mul_one,Real.mul_self_sqrt (hp x)]

theorem mass_collect {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (U : X → Matrix J I ℝ) :
    mass (collect p U) = expected p U := by
  rw [← mass_trans,mass_sum,Fintype.sum_prod_type_right]
  simp only [collect,transpose_apply,Matrix.of_apply,mul_pow,sq_sqrt (hp _)]
  simp only [expected,size,
    Matrix.trace,diag_apply,Matrix.mul_apply,transpose_apply,Finset.mul_sum,sq]

def Match (K : Matrix X X ℝ) (U V : X → Matrix J I ℝ) :=
  ∀ x y, (U x)ᵀ * V y = K x y • ((V y)ᵀ * V y)

omit [Fintype I] in
theorem transpose_pos (A : Matrix J I ℝ) : (Aᵀ*A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    posSemidef_conjTranspose_mul_self A

variable {p : X → ℝ} {K L : Matrix X X ℝ} {F G' : X → Matrix J I ℝ}
variable [DecidableEq X] [DecidableEq I]

theorem Match.blocks (h : Match K F G') (p : X → ℝ) :
    liftM I (squareAt p K) * blockDiagonal (fun x => (G' x)ᵀ*G' x) =
    (collect p F)ᵀ * collect p G' := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [left_entry,squareAt,Matrix.of_apply,mul_assoc]
  change _ * (K x y • ((G' y)ᵀ*G' y)) i j = _
  rw [← h,Matrix.mul_apply,Matrix.mul_apply,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  simp only [transpose_apply,collect,Matrix.of_apply]
  ring

theorem Match.test (h : Match K F G') (hp : ∀ x, 0 ≤ p x) (hk : ∀ x, K x x = 1)
    (hl : L.PosSemidef) (he : L*L = squareAt p K)
    (D : X → Matrix I I ℝ) (hd : ∀ x, short (D x)) :
    (∑ x, (D x * (p x • ((G' x)ᵀ*G' x) -
      ∑ y, (L x y)^2 • ((G' y)ᵀ*G' y))).trace)^2 ≤
      9*(expected p G' * (expected p F - expected p G')) := by
  have ha := coupled (fun x => transpose_pos (G' x)) hl hd he _ _ (h.blocks p)
  simp only [atLabel,square_at _ _ hp hk,mass_collect hp] at ha
  unfold expected size at *
  linarith only [ha]

end LogRank.Angle
