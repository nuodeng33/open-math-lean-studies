import SharedDegree

namespace KSShared

/-- Raw trace of the two holomorphic arrays, before using an inverse.
The codomain coordinates include the fixed polarization. -/
structure Form (K X : Type) [Field K] (m n d : ℕ) where
  point : X
  root : Fin n
  left : X → Fin n → Space K d →ₗ[K] Space K m
  right : X → Fin n → Space K m →ₗ[K] Space K d
  lower : Space K m →ₗ[K] Space K m
  upper : Space K m →ₗ[K] Space K m
  scalar : K
  unit : scalar ≠ 0
  clifford : ∀ u, upper (lower u) = scalar • u
  traceEq : ∀ x v, ∑ i, left x i (right x i v) = lower v
  frame : ∀ x, left x root = left point root
  detect : ∀ (z : Space K d →ₗ[K] K), z ≠ 0 →
    ∀ v : Space K m, v ≠ 0 → ∃ x, z (right x root v) ≠ 0

namespace Form
variable {K X : Type} [Field K] {m n d : ℕ}
variable (T : Form K X m n d)

def recover : Space K m →ₗ[K] Space K m := T.scalar⁻¹ • T.upper

theorem inverse (v : Space K m) : T.recover (T.lower v) = v := by
  change T.scalar⁻¹ • T.upper (T.lower v) = v
  rw [T.clifford,smul_smul,inv_mul_cancel₀ T.unit,one_smul]

theorem normalized (x : X) (v : Space K m) :
    ∑ i, (T.recover.comp (T.left x i)) (T.right x i v) = v := by
  simp only [LinearMap.comp_apply]
  rw [← map_sum,T.traceEq,T.inverse]

def toRows : Rows K X m n d where
  point := T.point
  root := T.root
  left x i := T.recover.comp (T.left x i)
  right := T.right
  traceEq := T.normalized
  frame x := by rw [T.frame]
  detect := T.detect

end Form

theorem bound {K X Y : Type} [Field K] {d n n' g g' a a' : ℕ}
    (L : Form K X 512 n d) (R : Form K Y 512 n' d)
    (A : Curves d g a) (B : Curves d g' a') :
    796 ≤ n'*a ∧ 796 ≤ n*a' :=
  shared L.toRows R.toRows A B

end KSShared
