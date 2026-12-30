module

public import LogRank.BrookReadBase
public import LogRank.BrookExp
public import LogRank.BrookPolyExt
public import LogRank.BrookWickPoly

/-! The real-point formula for the exponential determines its full quadrature energy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Compression
open scoped Classical

variable {I : Type} [Fintype I] {R : Type} [CommRing R] [Algebra ℝ R]
    {d k n : ℕ} {F : FieldOf I} {r : ℝ} {x : I → R} {L : R →ₗ[ℝ] ℝ}

omit [Fintype I] in
theorem tensorRead_invariant (L : R →ₗ[ℝ] ℝ) (x : I → R) (n : ℕ) :
    Invariant (tensorRead L x n) := by
  intro p σ
  exact congrArg L (Equiv.prod_comp σ (fun i => x (p i)))

omit [Fintype I] in
theorem tensorRead_cons (L : R →ₗ[ℝ] ℝ) (x : I → R) (i : I) (p : Tape I n) :
    tensorRead L x (n+1) (Match.cons i p) = tensorRead (wordShift L (x i)) x n p := by
  simp only [tensorRead,Fin.prod_univ_succ,Match.cons_zero,Match.cons_succ,wordShift_apply]

theorem tensorRead_power (L : R →ₗ[ℝ] ℝ) (x : I → R) (n : ℕ) (g : I → ℝ) :
    poly (tensorRead L x n) (fun i => (g i:ℂ)) =
      (L ((∑ i, g i • x i)^n) : ℂ) := by
  induction n generalizing L with
  | zero => simp [poly_empty,tensorRead]
  | succ n ih =>
    rw [poly_cons,pow_succ',Finset.sum_mul]
    simp only [tensorRead_cons,ih,map_sum,smul_mul_assoc,map_smul,smul_eq_mul,
      Complex.ofReal_sum,Complex.ofReal_mul,wordShift_apply]

theorem shortExp_expand (L : R →ₗ[ℝ] ℝ) (x : I → R) (d : ℕ) (r : ℝ) (g : I → ℝ) :
    (L (shortExp d (∑ i, (r*g i) • x i)) : ℂ) =
    ∑ n ∈ range (d+1), ((↑(r^n / (n.factorial:ℝ)):ℂ)) *
      poly (tensorRead L x n) (fun i => (g i:ℂ)) := by
  rw [shortExp,map_sum,Complex.ofReal_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [tensorRead_power]
  have he : (∑ i, (r*g i) • x i) = r • ∑ i, g i • x i := by
    simp only [Finset.smul_sum,smul_smul]
  rw [he,smul_pow,map_smul,map_smul]
  simp only [smul_eq_mul,Complex.ofReal_mul,div_eq_mul_inv]
  ring

theorem tensorRead_expand (hf : Within k F)
    (he : ∀ g : I → ℝ, F (fun i => (g i:ℂ)) =
      (L (shortExp d (∑ i, (r*g i) • x i)) : ℂ)) :
    F = ∑ n ∈ range (d+1), ((↑(r^n / (n.factorial:ℝ)):ℂ)) • poly (tensorRead L x n) := by
  apply hf.real_ext (m := d)
  · exact Within.sum _ fun n hn =>
      ((within_poly (tensorRead L x n)).mono (Nat.le_of_lt_succ (mem_range.mp hn))).smul _
  intro g
  rw [he,shortExp_expand,Finset.sum_apply]
  rfl

theorem tensorRead_sqMean (hf : Within k F)
    (he : ∀ g : I → ℝ, F (fun i => (g i:ℂ)) =
      (L (shortExp d (∑ i, (r*g i) • x i)) : ℂ)) :
    sqMean d F = ∑ n ∈ range (d+1),
      (r^(2*n) / (n.factorial:ℝ)) * en (tensorRead L x n) := by
  rw [tensorRead_expand hf he,← bracket_self,bracket_sum_left]
  refine sum_congr rfl fun n hn => ?_
  have hnd := Nat.le_of_lt_succ (mem_range.mp hn)
  rw [bracket_sum_right,sum_eq_single_of_mem n hn]
  · have ht := tensorRead_invariant L x n
    rw [bracket_smul_left,bracket_smul_right,bracket_poly_right hnd ht,← en]
    rw [Nat.mul_comm 2 n,pow_mul]
    field_simp
  intro m hm hmn
  rw [bracket_smul_left,bracket_smul_right,
    bracket_poly_zero hnd (Nat.le_of_lt_succ (mem_range.mp hm)) hmn.symm,mul_zero,mul_zero]

end LogRank.Square.Fast.Brook
