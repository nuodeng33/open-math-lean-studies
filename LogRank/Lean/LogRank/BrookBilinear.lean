module

public import LogRank.BrookSlopeMul

/-! Extending the letter product to real coefficient algebras. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {I J : Type} [Fintype I] [Fintype J] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k m n : ℕ} {t : ℝ} {P : Ideal R} {x y : I → R} {M : Matrix I (I × I) ℝ}


def fuse (M : Matrix I (I × I) ℝ) (x y : I → R) (i : I) : R :=
  ∑ j, ∑ k, M i (j,k) • (x j * y k)

theorem fuse_real (M : Matrix I (I × I) ℝ) (x y : I → ℝ) :
    fuse M x y = M *ᵥ Moment.tens x y := by
  funext i
  simp only [fuse,smul_eq_mul,mulVec,dotProduct,Fintype.sum_prod_type,Moment.tens]

theorem fuse_add_left (M : Matrix I (I × I) ℝ) (x y z : I → R) :
    fuse M (x+y) z = fuse M x z + fuse M y z := by
  funext i
  simp only [fuse, Pi.add_apply, add_mul, smul_add,sum_add_distrib]

theorem fuse_add_right (M : Matrix I (I × I) ℝ) (x y z : I → R) :
    fuse M x (y+z) = fuse M x y + fuse M x z := by
  funext i
  simp only [fuse,Pi.add_apply,mul_add,smul_add,sum_add_distrib]

theorem fuse_scale_left (M : Matrix I (I × I) ℝ) (c : ℝ) (x y : I → R) :
    fuse M (c • x) y = c • fuse M x y := by
  funext i
  simp only [fuse,Pi.smul_apply,smul_sum,smul_mul_assoc]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => smul_comm _ _ _

theorem fuse_scale_right (M : Matrix I (I × I) ℝ) (c : ℝ) (x y : I → R) :
    fuse M x (c • y) = c • fuse M x y := by
  funext i
  simp only [fuse,Pi.smul_apply,smul_sum,mul_smul_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => smul_comm _ _ _

def fusion (M : Matrix I (I × I) ℝ) : (I → R) →ₗ[ℝ] (I → R) →ₗ[ℝ] (I → R) where
  toFun x := {
    toFun := fuse M x
    map_add' := fuse_add_right M x
    map_smul' := fun c y => fuse_scale_right M c x y
  }
  map_add' := fun x y => LinearMap.ext fun z => fuse_add_left M x y z
  map_smul' := fun c x => LinearMap.ext fun z => fuse_scale_left M c x z

@[simp] theorem fuse_zero_left (M : Matrix I (I × I) ℝ) (x : I → R) : fuse M 0 x = 0 := by
  funext i
  simp [fuse]

@[simp] theorem fuse_zero_right (M : Matrix I (I × I) ℝ) (x : I → R) : fuse M x 0 = 0 := by
  funext i
  simp [fuse]

theorem fuse_sub_left (M : Matrix I (I × I) ℝ) (x y z : I → R) :
    fuse M (x-y) z = fuse M x z - fuse M y z :=
  ((fusion M).flip z).map_sub x y

theorem fuse_sub_right (M : Matrix I (I × I) ℝ) (x y z : I → R) :
    fuse M x (y-z) = fuse M x y - fuse M x z :=
  (fusion M x).map_sub y z

theorem Tangent.fuse_of [FiniteDimensional ℝ R] {a b : ℝ → I → R}
    (ha : Tangent a x t) (hb : Tangent b y t) (M : Matrix I (I × I) ℝ) :
    Tangent (fun s => fuse M (a s) (b s)) (fuse M x (b t) + fuse M (a t) y) t :=
  ha.bilinear hb (fusion M)

end LogRank.Square.Fast.Brook
