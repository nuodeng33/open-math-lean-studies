module

public import LogRank.BrookReadBase

/-! Appending another positive input pays for a contraction of a pair of slots. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {s : I → R} {x y : J → R} {z : K → R} {A B C : ℝ}

theorem wordShift_mul (L : R →ₗ[ℝ] ℝ) (a b : R) :
    wordShift L (a*b) = wordShift (wordShift L a) b := by
  apply LinearMap.ext
  intro u
  simp only [wordShift_apply,mul_assoc]

theorem ReadPrice.pair (hs : Deep P 1 s) (hp : P^(d+1) = ⊥) (ha : 64 ≤ A)
    (hx : ReadPrice d A s x B) (hz : ReadPrice d A s z C) (hc : 0 ≤ C) :
    ReadPrice d A s (fun p : J × K => x p.1 * z p.2) ((C/4096)*B) := by
  intro L
  rw [readHead,Fintype.sum_prod_type,mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hx L) (by positivity))
  rw [readHead,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [wordShift_mul]
  let μ := wordShift L (x i)
  apply (hz μ).trans
  have hA : (4096:ℝ) ≤ A^2 := by
    exact (show (4096:ℝ) = 64^2 by norm_num).trans_le
      (pow_le_pow_left₀ (by norm_num) ha 2)
  have h := (mul_le_mul_of_nonneg_right hA (readHead_nonneg d A s μ s)).trans
    (readHead_le hs hp A μ)
  apply le_trans (b := C/4096 * (4096 * readHead d A s μ s)) (le_of_eq (by ring))
  exact mul_le_mul_of_nonneg_left h (by positivity)

variable {M : Matrix J (J × J) ℝ}

theorem ReadPrice.fused (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (ha : 64 ≤ A) (hm : Cost M 16)
    (hx : ReadPrice d A s x B) (hy : ReadPrice d A s y C) (hc : 0 ≤ C) :
    ReadPrice d A s (fuse M x y) (16*((C/4096)*B)) := by
  apply (ReadPrice.pair hs hp ha hx hy hc).transform (by norm_num)
  intro L
  have he : (fun i => L (fuse M x y i)) =
      M *ᵥ (fun p => L (x p.1 * y p.2)) := by
    funext i
    simp only [fuse,map_sum,map_smul,smul_eq_mul,mulVec,dotProduct,Fintype.sum_prod_type]
  rw [he]
  exact hm _

theorem ReadPrice.strand_le (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (ha : 64 ≤ A) (hm : Cost M 16)
    (hx : ReadPrice d A s x 4) (n : ℕ) :
    ReadPrice d A s (strand M x n) (4*(1/16)^n) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [strand_succ]
    apply (ReadPrice.fused hs hp ha hm hx ih (by positivity)).mono
    rw [pow_succ]
    linarith only [show (0:ℝ) ≤ (1/16:ℝ)^n by positivity]

end LogRank.Square.Fast.Brook
