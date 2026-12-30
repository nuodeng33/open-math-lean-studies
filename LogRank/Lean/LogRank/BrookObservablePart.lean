module

public import LogRank.BrookObservable

/-! Letter derivatives insert marks. Vanishing of the top grade makes truncation exact. -/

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


variable {c : R} {L : R →ₗ[ℝ] ℝ}

theorem showAt_grade (L : R →ₗ[ℝ] ℝ) (hx : Deep P 1 x)
    (hp : P^(d+1) = ⊥) (hc : c ∈ P) :
    poly (tensorRead (wordShift L c) x d) = 0 := by
  have hz : tensorRead (wordShift L c) x d = 0 := by
    funext a
    have h := Ideal.mul_mem_mul hc (hx.word_prod a)
    rw [← pow_succ',hp,Ideal.mem_bot] at h
    rw [tensorRead,wordShift_apply,h,map_zero]
    rfl
  funext g
  simp [hz,poly]

theorem showAt_cut (d : ℕ) (L : R →ₗ[ℝ] ℝ) (x : I → R) (c : R)
    (h : ∀ n, k < n → tensorRead (wordShift L c) x n = 0) :
    Within k (showAt d L x c) := by
  apply Within.sum
  intro n _
  by_cases hn : n ≤ k
  · rw [← Complex.ofReal_inv]
    exact ((within_poly _).mono hn).smul _
  have hz : poly (tensorRead (wordShift L c) x n) = 0 := by
    funext g
    simp [h n (not_le.mp hn),poly]
  rw [hz,smul_zero]
  exact Within.zero _

theorem showAt_marked (L : R →ₗ[ℝ] ℝ) (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hc : c ∈ P) : Within (d-1) (showAt d L x c) := by
  apply showAt_cut
  intro n hn
  funext a
  have h := Ideal.mul_mem_mul hc (hx.word_prod a)
  rw [← pow_succ'] at h
  have h' := Ideal.pow_le_pow_right (show d+1 ≤ n+1 by omega) h
  rw [hp,Ideal.mem_bot] at h'
  rw [tensorRead,wordShift_apply,h',map_zero]
  rfl

theorem part_showAt (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (L : R →ₗ[ℝ] ℝ) (c : R) (i : I) :
    part i (showAt d L x c) = showAt d L x (c*x i) := by
  have hw (n : ℕ) (hn : n ∈ range (d+1)) :
      Within d (((↑(n.factorial:ℝ) : ℂ))⁻¹ • poly (tensorRead (wordShift L c) x n)) := by
    rw [← Complex.ofReal_inv]
    exact ((within_poly _).mono (Nat.le_of_lt_succ (mem_range.mp hn))).smul _
  have hc : c*x i ∈ P := Ideal.mul_mem_left _ _ (by simpa only [pow_one] using hx i)
  rw [showAt,part_sum i _ hw,sum_range_succ',showAt,sum_range_succ,
    showAt_grade L hx hp hc,smul_zero,add_zero,part_smul _ (within_poly _),
    poly_empty,part_const,smul_zero,add_zero]
  refine sum_congr rfl fun n _ => ?_
  rw [part_smul _ (within_poly _),part_poly _ (tensorRead_invariant _ _ _),smul_smul]
  have he : (↑((n+1).factorial:ℝ):ℂ)⁻¹ * ((n:ℂ)+1) = (↑(n.factorial:ℝ):ℂ)⁻¹ := by
    rw [← Nat.cast_succ]
    simp only [Nat.factorial_succ,Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
    field_simp
  simp only [he,tensorRead_cons,wordShift_mul]

theorem wordPart_showAt (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (L : R →ₗ[ℝ] ℝ) (c : R) (p : Tape I n) :
    wordPart p (showAt d L x c) = showAt d L x (c * ∏ j, x (p j)) := by
  induction n generalizing c with
  | zero => simp [wordPart_zero]
  | succ n ih =>
    rw [wordPart,part_showAt hx hp,ih,Fin.prod_univ_succ,mul_assoc]
    rfl

end LogRank.Square.Fast.Brook
