module

public import LogRank.FastInvLift

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {Z I : Type} [Fintype Z] [Fintype I] {d k : ℕ}

theorem pascal {R : Type} [CommSemiring R] (k : ℕ) (F : ℕ → R) :
    (∑ s ∈ range (k+1+1), ((k+1).choose s:R) * F s) =
      (∑ s ∈ range (k+1), (k.choose s:R) * F s) +
      ∑ s ∈ range (k+1), (k.choose s:R) * F (s+1) := by
  rw [sum_range_succ' (fun s => ((k+1).choose s:R) * F s)]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_succ_succ,Nat.cast_add,
    add_mul,sum_add_distrib]
  rw [sum_range_succ' (fun s => (k.choose s:R) * F s),sum_range_succ
    (fun s => (k.choose (s+1):R) * F (s+1))]
  simp only [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.choose_eq_zero_of_lt
    (Nat.lt_succ_self k),Nat.cast_zero,zero_mul,add_zero]
  ac_rfl

def band (a : ℕ → ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ)
    (k : ℕ) (x : Tape (Option I) k) := a (used x) * read (extCol H) f k x

omit [Fintype I] in
theorem band_some (a : ℕ → ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (i : I)
    (x : Tape (Option I) k) :
    band a H f (k+1) (Match.cons (some i) x) =
    band (fun j => a (j+1)) H (takeCol H i f) k x := by
  rw [band,band,used_some,take_read,take_some]

omit [Fintype I] in
theorem band_none (a : ℕ → ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ)
    (x : Tape (Option I) k) :
    band a H f (k+1) (Match.cons none x) = band a H f k x := by
  rw [band,band,used_none,take_read,take_none]

theorem band_en (a : ℕ → ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (k : ℕ) :
    en (band a H f k) =
      ∑ s ∈ range (k+1), (k.choose s:ℝ) * (a s ^ 2 * en (read H f s)) := by
  induction k generalizing a f with
  | zero => simp [en_sum,band,used,read_nil,mul_pow]
  | succ k ih =>
    have he : en (band a H f (k+1)) = en (band a H f k) +
        ∑ i, en (band (fun j => a (j+1)) H (takeCol H i f) k) := by
      rw [en_sum,Match.sum_cons,Fintype.sum_option]
      simp only [en_sum,band_none,band_some]
    rw [he,pascal k (fun s => a s ^ 2 * en (read H f s))]
    simp only [ih]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    simp only [en_sum,Match.sum_cons,take_read,← mul_sum]

theorem band_poly (a : ℕ → ℝ) (H : Matrix (Key Z d) I ℝ) (f : Key Z d → ℝ) (k : ℕ)
    (g : Option I → ℂ) :
    poly (band a H f k) g =
      ∑ s ∈ range (k+1), (k.choose s:ℂ) *
        ((a s:ℂ) * g none ^ (k-s) * poly (read H f s) (fun i => g (some i))) := by
  induction k generalizing a f with
  | zero => simp [poly,band,mono,used,read_nil]
  | succ k ih =>
    rw [poly_cons,Fintype.sum_option,pascal k (fun s =>
      (a s:ℂ) * g none ^ (k+1-s) * poly (read H f s) (fun i => g (some i)))]
    simp only [band_none,band_some,ih]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [show k+1-s = k-s+1 by have := mem_range.mp hs; omega,pow_succ]
      ring
    · simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [poly_cons]
      simp only [Nat.add_sub_add_right,take_read,mul_sum]
      exact sum_congr rfl fun _ _ => by ring

end LogRank.Square.Fast
