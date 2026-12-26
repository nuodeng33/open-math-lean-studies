module

public import TensorFrontiers.TR10.Basic
public import TensorFrontiers.Exact.Atoms

/-! Complex expressions compiled as pairs of integral real polynomials. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open TensorFrontiers.Exact Set
open scoped Classical

namespace TensorFrontiers.TR10


abbrev PairExpr (ι : Type) := ZPoly ι × ZPoly ι

namespace PairExpr
variable {ι : Type}

def read (x : ι → ℝ) (z : PairExpr ι) : ℂ := ⟨atPoint x z.1, atPoint x z.2⟩

def mul (z w : PairExpr ι) : PairExpr ι :=
  (z.1*w.1 - z.2*w.2, z.1*w.2 + z.2*w.1)

def prod : {d : ℕ} → (Fin d → PairExpr ι) → PairExpr ι
  | 0, _ => (1,0)
  | _+1, f => mul (f 0) (prod (fun i => f i.succ))

def sum {r : ℕ} (f : Fin r → PairExpr ι) : PairExpr ι :=
  (∑ j, (f j).1, ∑ j, (f j).2)

def sq (z : PairExpr ι) := z.1 ^ 2 + z.2 ^ 2

@[simp] theorem read_sub (x : ι → ℝ) (z w : PairExpr ι) :
    read x (z - w) = read x z - read x w := by
  apply Complex.ext <;> simp [read]

@[simp] theorem read_mul (x : ι → ℝ) (z w : PairExpr ι) :
    read x (mul z w) = read x z * read x w := by
  apply Complex.ext <;> simp [read,mul]

@[simp] theorem read_prod {d : ℕ} (x : ι → ℝ) (f : Fin d → PairExpr ι) :
    read x (prod f) = ∏ i, read x (f i) := by
  induction d with
  | zero => apply Complex.ext <;> simp [read,prod]
  | succ d ih => rw [prod,read_mul,ih,Fin.prod_univ_succ]

@[simp] theorem read_sum {r : ℕ} (x : ι → ℝ) (f : Fin r → PairExpr ι) :
    read x (sum f) = ∑ i, read x (f i) := by
  apply Complex.ext <;> simp [read,sum,Complex.re_sum,Complex.im_sum]

@[simp] theorem eval_sq (x : ι → ℝ) (z : PairExpr ι) :
    atPoint x (sq z) = ‖read x z‖ ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [sq,read,pow_two]

variable {d n : ℕ}

def near (A B : Word d n → PairExpr ι) (p : ZPoly ι) : Test ι :=
  Test.each fun a => Test.pos (p ^ 2 - sq (A a - B a))

def bounded (A : Word d n → PairExpr ι) : Test ι :=
  Test.each fun a => Test.leZero (sq (A a) - 1)

def symm (A : Word d n → PairExpr ι) : Test ι :=
  Test.each fun π : Equiv.Perm (Fin d) =>
    Test.each fun a => Test.eqZero (sq (A (a ∘ π) - A a))

theorem near_iff (A B : Word d n → PairExpr ι) (p : ZPoly ι)
    (x : ι → ℝ) (hp : 0 < atPoint x p) :
    (near A B p).accepts x ↔ dist (read x ∘ A) (read x ∘ B) < atPoint x p := by
  rw [dist_pi_lt_iff hp]
  apply forall_congr'
  intro a
  change 0 < atPoint x (p ^ 2 - sq (A a - B a)) ↔ _
  rw [map_sub,map_pow,eval_sq,read_sub,sub_pos, sq_lt_sq₀ (norm_nonneg _) hp.le,dist_eq_norm]
  rfl

theorem bounded_iff (A : Word d n → PairExpr ι) (x : ι → ℝ) :
    (bounded A).accepts x ↔ ‖read x ∘ A‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  apply forall_congr'
  intro a
  change atPoint x (sq (A a) - 1) ≤ 0 ↔ ‖read x (A a)‖ ≤ 1
  rw [map_sub,map_one,eval_sq,sub_nonpos,sq_le_one_iff_abs_le_one,abs_of_nonneg (norm_nonneg _)]

theorem symm_iff (A : Word d n → PairExpr ι) (x : ι → ℝ) :
    (symm A).accepts x ↔ Symmetric (read x ∘ A) := by
  apply forall_congr'
  intro π
  apply forall_congr'
  intro a
  change atPoint x (sq (A (a ∘ π) - A a)) = 0 ↔ _
  rw [eval_sq,read_sub,sq_eq_zero_iff,norm_eq_zero,sub_eq_zero]
  rfl

end PairExpr

end TensorFrontiers.TR10
