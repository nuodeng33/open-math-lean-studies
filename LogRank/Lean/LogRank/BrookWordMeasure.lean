module

public import LogRank.BrookOrder
public import LogRank.SquareSlotCost

/-! Measuring all suffixes of a nilpotent family with one arbitrary linear functional. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {I J : Type} [Fintype I] [Fintype J]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {s : I → R} {L : ℝ}

def wordShift (f : R →ₗ[ℝ] ℝ) (a : R) : R →ₗ[ℝ] ℝ :=
  f.comp (LinearMap.mul ℝ R a)

theorem wordShift_apply (f : R →ₗ[ℝ] ℝ) (a b : R) : wordShift f a b = f (a*b) := rfl

def wordReading (s : I → R) (f : R →ₗ[ℝ] ℝ) (n : ℕ) (w : Tape I n) : ℝ :=
  f (∏ j, s (w j))

theorem wordReading_zero (s : I → R) (f : R →ₗ[ℝ] ℝ) :
    en (wordReading s f 0) = (f 1)^2 := by
  simp [en_sum,wordReading]

theorem wordReading_step (s : I → R) (f : R →ₗ[ℝ] ℝ) (n : ℕ) :
    en (wordReading s f (n+1)) = ∑ i, en (wordReading s (wordShift f (s i)) n) := by
  rw [en_sum,Match.sum_cons]
  simp only [wordReading,Fin.prod_univ_succ,Match.cons_zero,Match.cons_succ,
    en_sum,wordShift_apply]

omit [Fintype I] [Algebra ℝ R] in
theorem Deep.word_prod (hs : Deep P 1 s) (w : Tape I n) : (∏ j, s (w j)) ∈ P^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ,pow_succ']
    exact Ideal.mul_mem_mul (by simpa only [pow_one] using hs (w 0))
      (ih (fun j => w j.succ))

omit [Fintype I] in
theorem Deep.wordReading_zero (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (f : R →ₗ[ℝ] ℝ) (hn : d < n) : wordReading s f n = 0 := by
  funext w
  have h := Ideal.pow_le_pow_right hn (hs.word_prod w)
  rw [hp] at h
  rw [wordReading,Ideal.mem_bot.mp h,map_zero]
  rfl

def wordMeasure (d : ℕ) (L : ℝ) (s : I → R) (f : R →ₗ[ℝ] ℝ) : ℝ :=
  ∑ n ∈ range (d+1), L^(2*n) * en (wordReading s f n)

theorem wordMeasure_nonneg (d : ℕ) (L : ℝ) (s : I → R) (f : R →ₗ[ℝ] ℝ) :
    0 ≤ wordMeasure d L s f :=
  sum_nonneg fun n _ => mul_nonneg (by rw [pow_mul]; positivity) (en_nn _)

theorem wordMeasure_le {X : ℝ} (f : R →ₗ[ℝ] ℝ)
    (h : ∀ n ≤ d, L^(2*n) * en (wordReading s f n) ≤ X) :
    wordMeasure d L s f ≤ (d+1:ℝ)*X := by
  apply (sum_le_sum (s := range (d+1)) fun n hn => h n (Nat.le_of_lt_succ (mem_range.mp hn))).trans
  simp

theorem wordMeasure_step (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (L : ℝ) (f : R →ₗ[ℝ] ℝ) :
    wordMeasure d L s f =
      (f 1)^2 + L^2 * ∑ i, wordMeasure d L s (wordShift f (s i)) := by
  have hz : en (wordReading s f (d+1)) = 0 := by
    rw [hs.wordReading_zero hp f (Nat.lt_succ_self d)]
    simp [en_sum]
  have he : wordMeasure d L s f =
      ∑ n ∈ range (d+1+1), L^(2*n) * en (wordReading s f n) := by
    rw [sum_range_succ,hz,mul_zero,add_zero]
    rfl
  rw [he,sum_range_succ',wordReading_zero,mul_zero,pow_zero,one_mul,add_comm]
  congr 1
  unfold wordMeasure
  rw [sum_comm (s := (univ : Finset I)),Finset.mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [wordReading_step,Nat.mul_succ,pow_add,mul_comm (L^(2*j)) (L^2),mul_assoc,
    ← Finset.mul_sum]

theorem wordMeasure_test (d : ℕ) (L : ℝ) (s : I → R) (f : R →ₗ[ℝ] ℝ) (x : J → R) :
    (∑ i, wordMeasure d L s (wordShift f (x i))) =
    ∑ n ∈ range (d+1), L^(2*n) * ∑ w : Tape I n,
      en (fun i => wordShift f (∏ j, s (w j)) (x i)) := by
  unfold wordMeasure
  rw [sum_comm]
  refine sum_congr rfl fun n _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [en_sum,wordReading,wordShift_apply]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun i _ => by rw [mul_comm (x i)]

end LogRank.Square.Fast.Brook
