module

public import LogRank.BrookResolve

/-! Convolution of the ordered chains truncated by positive word degree. -/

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


theorem triangle_sum {E : Type} [AddCommMonoid E] (f : ℕ → ℕ → E) (d : ℕ) :
    (∑ n ∈ range d, ∑ j : Fin (n+1), f j.val (n-j.val)) =
      ∑ j ∈ range d, ∑ l ∈ range (d-j), f j l := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,ih,Fin.sum_univ_eq_sum_range (fun j => f j (d-j)),
      sum_range_succ (fun j => f j (d-j)),
      sum_range_succ (fun j => ∑ l ∈ range (d+1-j), f j l),← add_assoc,← sum_add_distrib]
    simp only [Nat.sub_self,Nat.add_sub_cancel_left,sum_range_one]
    refine congrArg (· + f d 0) (sum_congr rfl fun j hj => ?_)
    have h : d+1-j = d-j+1 := by have := mem_range.mp hj;omega
    rw [h,sum_range_succ]

theorem triangle_square {E : Type} [AddCommMonoid E] (f : ℕ → ℕ → E)
    (hf : ∀ j l, d ≤ j+l → f j l = 0) :
    (∑ n ∈ range d, ∑ j : Fin (n+1), f j.val (n-j.val)) =
      ∑ j ∈ range (d+1), ∑ l ∈ range d, f j l := by
  rw [triangle_sum,sum_range_succ (fun j => ∑ l ∈ range d, f j l)]
  rw [sum_eq_zero (f:=f d) (s:=range d) (fun i _ => hf _ _ (by omega)),add_zero]
  refine sum_congr rfl fun j _ => sum_subset (range_mono (Nat.sub_le _ _)) ?_
  intro l _ hl
  exact hf _ _ (by simp only [mem_range] at hl; omega)

theorem resolve_rule (M : Matrix I (I × I) ℝ) (w : I → ℝ)
    (hx : Deep P 1 x) (hp : P^(d+1) = ⊥) (y : I → R) :
    Responds M d w x y (resolve M d w x y) := by
  let B := fun n => response (invChain M w n) x y
  let H (i j : ℕ) := ((j+1).factorial:ℝ)⁻¹ • fuse M (B i) (strand M x j)
  have hz (i j : ℕ) (h : d ≤ i+j) : H i j = 0 :=
    ((hx.response_of _ y).fused (hx.strand_of M j) M).scale _ |>.vanish hp (by omega)
  have he : fuse M (resolve M d w x y) (series M d x) =
      ∑ n ∈ range d, ∑ j : Fin (n+1), H j.val (n-j.val) := by
    rw [triangle_square H hz,resolve]
    change (fusion M).flip (series M d x) _ = _
    rw [map_sum]
    exact sum_congr rfl fun j _ => fuse_series _ _ _ _
  have ht (n : ℕ) :
      B (n+1) = -tint w (∑ j : Fin (n+1), H j.val (n-j.val)) := by
    unfold B
    rw [response_invChain_succ,response_rawInv]
    funext i
    simp only [Pi.neg_apply,tint,smul_neg,response_strand,H,B]
  rw [Responds, he]
  change (∑ j ∈ range (d+1), B j) + _ = _
  rw [sum_range_succ',show B 0 = y from response_invChain_zero _ _ _ _]
  have hh : (∑ n ∈ range d, B (n+1)) =
      -tint w (∑ n ∈ range d, ∑ j : Fin (n+1), H j.val (n-j.val)) := by
    simp_rw [ht]
    funext i
    simp only [Finset.sum_apply,Pi.neg_apply,tint,smul_sum,sum_neg_distrib]
  rw [hh]
  abel

end LogRank.Square.Fast.Brook
