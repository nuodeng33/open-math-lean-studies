module

public import LogRank.BrookReadPoly
public import LogRank.BrookReadFusion
public import LogRank.BrookAct

/-! Polynomial tests of weighted exponentials, with a separate marked coefficient. -/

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


def showAt (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (c : R) : FieldOf I :=
  ∑ n ∈ range (d+1), ((↑(n.factorial:ℝ) : ℂ))⁻¹ • poly (tensorRead (wordShift L c) z n)

theorem showAt_within (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (c : R) :
    Within d (showAt d L z c) := by
  apply Within.sum
  intro n hn
  rw [← Complex.ofReal_inv]
  exact ((within_poly _).mono (Nat.le_of_lt_succ (mem_range.mp hn))).smul _

theorem showAt_real (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (c : R) (g : I → ℝ) :
    showAt d L z c (fun i => (g i:ℂ)) =
      (L (c * shortExp d (∑ i, g i • z i)) : ℂ) := by
  simpa only [one_mul,one_pow,one_div,Complex.ofReal_inv,wordShift_apply,showAt,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using
    (shortExp_expand (wordShift L c) z d 1 g).symm

theorem showAt_real_scale (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (r : ℝ) (g : I → ℝ) :
    showAt d L (r • z) 1 (fun i => (g i:ℂ)) =
      (L (shortExp d (∑ i, (r*g i) • z i)) : ℂ) := by
  simp only [showAt_real,one_mul,Pi.smul_apply,smul_smul,mul_comm r]

theorem showAt_zero (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) :
    showAt d L z 0 = 0 := by
  apply (showAt_within ..).real_ext (Within.zero 0)
  intro g
  simp [showAt_real]

theorem showAt_add (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (a b : R) :
    showAt d L z (a+b) = showAt d L z a + showAt d L z b := by
  apply (showAt_within ..).real_ext ((showAt_within d L z a).add (showAt_within ..))
  intro g
  simp only [showAt_real,Pi.add_apply,add_mul,map_add,Complex.ofReal_add]

theorem showAt_smul (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (r : ℝ) (a : R) :
    showAt d L z (r • a) = (r:ℂ) • showAt d L z a := by
  apply (showAt_within ..).real_ext ((showAt_within d L z a).smul r)
  intro g
  simp only [showAt_real,Pi.smul_apply,smul_mul_assoc,map_smul,smul_eq_mul,Complex.ofReal_mul]

def display (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) : R →ₗ[ℝ] FieldOf I where
  toFun := showAt d L z
  map_add' := showAt_add d L z
  map_smul' := by
    intro r a
    exact showAt_smul d L z r a

omit [Fintype J] in
theorem showAt_sum (d : ℕ) (L : R →ₗ[ℝ] ℝ) (z : I → R) (s : Finset J) (a : J → R) :
    showAt d L z (∑ j ∈ s, a j) = ∑ j ∈ s, showAt d L z (a j) :=
  map_sum (display d L z) a s

end LogRank.Square.Fast.Brook
