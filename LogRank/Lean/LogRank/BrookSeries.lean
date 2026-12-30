module

public import LogRank.BrookLaw
public import LogRank.BrookOrder

/-! Finite nonunital powers and their differentials in the coefficient algebra. -/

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


/-- The index counts multiplications. There is one more leaf. -/
def strand (M : Matrix I (I × I) ℝ) (x : I → R) : ℕ → I → R
  | 0 => x
  | n+1 => fuse M x (strand M x n)

@[simp] theorem strand_zero (M : Matrix I (I × I) ℝ) (x : I → R) :
    strand M x 0 = x := rfl

theorem strand_succ (M : Matrix I (I × I) ℝ) (x : I → R) (n : ℕ) :
    strand M x (n+1) = fuse M x (strand M x n) := rfl

theorem Deep.strand_of (hx : Deep P 1 x) (M : Matrix I (I × I) ℝ) (n : ℕ) :
    Deep P (n+1) (strand M x n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [strand_succ,show n+1+1 = 1+(n+1) by omega]
    exact hx.fused ih M

theorem Deep.strand_pos (hx : Deep P 1 x) (M : Matrix I (I × I) ℝ) (n : ℕ) :
    Deep P 1 (strand M x n) :=
  (hx.strand_of M n).lower (by omega)

theorem Deep.strand_diff (hx : Deep P 1 x) (hy : Deep P 1 y)
    (hd : Deep P n (x-y)) (M : Matrix I (I × I) ℝ) (m : ℕ) :
    Deep P (n+m) (strand M x m - strand M y m) := by
  induction m with
  | zero => exact hd
  | succ m ih =>
    have ha := hd.fused (hx.strand_of M m) M
    have hb := hy.fused ih M
    rw [show 1+(n+m)=n+(m+1) by omega] at hb
    have h := ha.add hb
    rw [fuse_sub_left,fuse_sub_right,sub_add_sub_cancel] at h
    exact h

theorem Tangent.strand_of [FiniteDimensional ℝ R] (h : Law M)
    {a : ℝ → I → R} (ha : Tangent a x t) (n : ℕ) :
    Tangent (fun s => strand M (a s) (n+1))
      (((n:ℝ)+2) • fuse M x (strand M (a t) n)) t := by
  induction n with
  | zero =>
    have hb := ha.fuse_of ha M
    rw [h.comm (a t),← two_smul ℝ] at hb
    rw [Nat.cast_zero,zero_add (2:ℝ)]
    exact hb
  | succ n ih =>
    have hb := ha.fuse_of ih M
    rw [fuse_scale_right,← h.assoc (a t) x _,h.comm (a t) x,h.assoc] at hb
    rw [Nat.cast_succ,show (n:ℝ)+1+2=1+(n+2) by ring,add_smul,one_smul]
    rw [← strand_succ M (a t) n] at hb
    exact hb

def series (M : Matrix I (I × I) ℝ) (d : ℕ) (x : I → R) : I → R :=
  ∑ n ∈ range d, ((n+1).factorial:ℝ)⁻¹ • strand M x n

theorem Deep.series_pos (hx : Deep P 1 x) (M : Matrix I (I × I) ℝ) (d : ℕ) :
    Deep P 1 (series M d x) :=
  Deep.sum fun n _ => (hx.strand_pos M n).scale _

@[simp] theorem series_zero (M : Matrix I (I × I) ℝ) (d : ℕ) :
    series M d (0 : I → R) = 0 := by
  refine sum_eq_zero fun n _ => ?_
  cases n with
  | zero => simp
  | succ n => simp [strand_succ]

end LogRank.Square.Fast.Brook
