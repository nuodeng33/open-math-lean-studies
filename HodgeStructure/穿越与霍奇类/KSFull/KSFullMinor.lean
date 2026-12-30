import KSFullBorder

namespace KSFull
open NineTable Finset

def K (A X0 : Q4) (i : I) := delta i.1 i.2 * A.det -
    2 * (A.cramer (fun j => X0 j i.1)) i.2

theorem measuredMix (a b c d : Affine) :
    K (arr a.t b.t c.t d.t) (arr a.x b.x c.x d.x) =
      mix a b c d (det a.t b.t c.t d.t) := by
  funext i
  rw [K, Matrix.cramer_apply, colArr, detArr, detArr]
  rfl

def bx {n : ℕ} (X0 : Q4) (v : Fin n → Row) : Matrix R (Fin n) ℤ :=
  Matrix.of fun i j => ∑ k, X0 i k * v j k

def by2 {n : ℕ} (y : Fin n → Row) : Matrix (Fin n) R ℤ :=
  Matrix.of fun i j => 2 * y i j

def bxy {n : ℕ} (x y : Fin n → Row) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => ∑ k, x j k * y i k

def evalRow (h : I → ℤ) (x y : Row) : ℤ :=
   ∑ i, ∑ j, h (i,j) * x i * y j

def border {n : ℕ} (A X0 : Q4) (x y : Fin n → Row) : ℤ :=
  (Matrix.fromBlocks A (bx X0 x) (by2 y) (bxy x y)).det

def rhs {n : ℕ} (h : I → ℤ) (x y : Fin n → Row) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => evalRow h (x j) (y i)

theorem coefficientMatrix {n : ℕ} (A X0 : Q4) (x y : Fin n → Row) :
    A.det • bxy x y - by2 y * A.adjugate * bx X0 x = rhs (K A X0) x y := by
  ext u v
  rw [Matrix.sub_apply, Matrix.smul_apply]
  simp only [zsmul_eq_mul, rhs, bxy, Matrix.of_apply,
    evalRow, K, sub_mul, sum_sub_distrib]
  congr 1
  · simp [delta,ite_mul,mul_sum,mul_assoc]
  · rw [Matrix.mul_assoc]
    simp only [Matrix.mul_apply, by2, bx, Matrix.of_apply, Matrix.cramer_eq_adjugate_mulVec,
        Matrix.mulVec,dotProduct,mul_sum,sum_mul]
    conv_lhs => arg 2; ext; rw [sum_comm]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro k _
    ring

theorem borderEq {n : ℕ} (A X0 : Q4) (x y : Fin n → Row) :
    A.det ^ n * border A X0 x y = A.det * (rhs (K A X0) x y).det := by
  rw [border, schur, coefficientMatrix]

def one (A X0 : Q4) (x y : Row) := border A X0 ![x] ![y]
def twice (A X0 : Q4) (w x y z : Row) := border A X0 ![w,x] ![y,z]

theorem firstMinor (A X0 : Q4) (a b : Row) :
    A.det * one A X0 a b = A.det * evalRow (K A X0) a b := by
  simpa only [one,pow_one, Matrix.det_fin_one,rhs, Matrix.of_apply,Matrix.cons_val_zero]
    using borderEq A X0 ![a] ![b]

theorem secondMinor (A X0 : Q4) (a b c d : Row) :
    A.det^2 * twice A X0 a b c d = A.det *
      (evalRow (K A X0) a c * evalRow (K A X0) b d -
       evalRow (K A X0) b c * evalRow (K A X0) a d) := by
  simpa only [twice,Matrix.det_fin_two,rhs, Matrix.of_apply,Matrix.cons_val_zero,
     Matrix.cons_val_one] using borderEq A X0 ![a,b] ![c,d]

end KSFull
