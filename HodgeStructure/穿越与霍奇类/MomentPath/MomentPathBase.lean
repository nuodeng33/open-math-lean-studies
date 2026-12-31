import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

noncomputable section
open Matrix
namespace MomentPath

variable {n q : ℕ} {K : Type*} [Field K]

abbrev Sq (K : Type*) (n : ℕ) := Matrix (Fin n) (Fin n) K

def mu (A : Sq K n) (c z : Fin n → K) (i : ℕ) : K := c ⬝ᵥ (A^i *ᵥ z)

def hankel (m : ℕ → K) (q k : ℕ) : Sq K q :=
  Matrix.of fun i j => m (k + i.val + j.val)

def reads (A : Sq K n) (c : Fin n → K) (q k : ℕ) : Matrix (Fin q) (Fin n) K :=
  Matrix.of fun i => c ᵥ* (A^(k+i.val))

def orbit (A : Sq K n) (z : Fin n → K) (q : ℕ) : Matrix (Fin n) (Fin q) K :=
  Matrix.of fun i j => (A^j.val *ᵥ z) i

theorem factor (A : Sq K n) (c z : Fin n → K) (q k : ℕ) :
    hankel (mu A c z) q k = reads A c q k * orbit A z q := by
  ext i j
  change c ⬝ᵥ (A^(k+i.val+j.val) *ᵥ z) =
    (c ᵥ* A^(k+i.val)) ⬝ᵥ (A^j.val *ᵥ z)
  rw [pow_add,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec]

theorem limit (A : Sq K n) (c z : Fin n → K) (q k : ℕ) :
    (hankel (mu A c z) q k).rank ≤ min q n := by
  apply le_min
  · simpa using rank_le_card_width (hankel (mu A c z) q k)
  rw [factor]
  exact (rank_mul_le_right _ _).trans (by simpa using rank_le_card_height (orbit A z q))

omit [Field K] in
theorem principal (m : ℕ → K) (k : ℕ) (hq : q ≤ n) :
    (hankel m n k).submatrix (Fin.castLE hq) (Fin.castLE hq) = hankel m q k := rfl

theorem unit_rank {A : Sq K n} (h : IsUnit A) : A.rank = n := by
  simpa only [Fintype.card_fin] using A.rank_of_isUnit h

theorem full_lower (m : ℕ → K) (k : ℕ) (hq : n ≤ q) (h : IsUnit (hankel m n k)) :
    n ≤ (hankel m q k).rank := by
  have u := rank_submatrix_le (hankel m q k) (Fin.castLE hq) (Fin.castLE hq)
  rwa [principal,unit_rank h] at u

theorem recover {A : Sq K n} {c z : Fin n → K} {k : ℕ}
    (h : IsUnit (hankel (mu A c z) n k)) (x : Fin n → K) :
    orbit A z n *ᵥ ((hankel (mu A c z) n k)⁻¹ *ᵥ (reads A c n k *ᵥ x)) = x := by
  let T := reads A c n k
  let U := orbit A z n
  have hh : IsUnit (T * U) := by rw [factor] at h; exact h
  have hu : IsUnit T.det := by
    rw [isUnit_iff_isUnit_det,det_mul] at hh
    exact isUnit_of_mul_isUnit_left hh
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det T).mpr hu)
  change T *ᵥ U *ᵥ ((hankel (mu A c z) n k)⁻¹ *ᵥ (T *ᵥ x)) = T *ᵥ x
  have ht : T * U = hankel (mu A c z) n k := (factor ..).symm
  rw [mulVec_mulVec _ T U,ht,mulVec_mulVec,
    mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h),one_mulVec]

end MomentPath
