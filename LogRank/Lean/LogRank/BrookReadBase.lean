module

public import LogRank.BrookWordMeasure
public import LogRank.BrookChart

/-! A quadratic bound for replacing the first letter, tested against every suffix.
Only nonempty words are charged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {s : I → R} {x y : J → R} {z : K → R} {A B C : ℝ}

def tensorRead (L : R →ₗ[ℝ] ℝ) (x : I → R) (n : ℕ) (p : Tape I n) : ℝ :=
  L (∏ i, x (p i))

def readHead (d : ℕ) (A : ℝ) (s : I → R) (L : R →ₗ[ℝ] ℝ) (x : J → R) : ℝ :=
  ∑ i, wordMeasure d A s (wordShift L (x i))

def ReadPrice (d : ℕ) (A : ℝ) (s : I → R) (x : J → R) (C : ℝ) : Prop :=
  ∀ L : R →ₗ[ℝ] ℝ, readHead d A s L x ≤ C * readHead d A s L s

theorem readHead_nonneg (d : ℕ) (A : ℝ) (s : I → R) (L : R →ₗ[ℝ] ℝ) (x : J → R) :
    0 ≤ readHead d A s L x :=
  sum_nonneg fun _ _ => wordMeasure_nonneg _ _ _ _

theorem readHead_le (hs : Deep P 1 s) (hp : P^(d+1) = ⊥)
    (A : ℝ) (L : R →ₗ[ℝ] ℝ) :
    A^2 * readHead d A s L s ≤ wordMeasure d A s L := by
  rw [wordMeasure_step hs hp,readHead]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem readHead_test (d : ℕ) (A : ℝ) (s : I → R) (L : R →ₗ[ℝ] ℝ) (x : J → R) :
    readHead d A s L x =
    ∑ n ∈ range (d+1), A^(2*n) * ∑ p : Tape I n,
      en (fun i => wordShift L (∏ j, s (p j)) (x i)) :=
  wordMeasure_test d A s L x

theorem ReadPrice.source (d : ℕ) (A : ℝ) (s : I → R) : ReadPrice d A s s 1 :=
  fun _ => le_of_eq (one_mul _).symm

theorem ReadPrice.zero (d : ℕ) (A : ℝ) (s : I → R) : ReadPrice d A s (0 : J → R) 0 := by
  intro L
  simp [readHead_test,en_sum]

theorem ReadPrice.mono (h : ReadPrice d A s x B) (hbc : B ≤ C) :
    ReadPrice d A s x C :=
  fun L => (h L).trans (mul_le_mul_of_nonneg_right hbc (readHead_nonneg _ _ _ _ _))

theorem ReadPrice.transform (hx : ReadPrice d A s x B) (hc : 0 ≤ C)
    (h : ∀ L : R →ₗ[ℝ] ℝ, en (fun i => L (z i)) ≤ C * en (fun i => L (x i))) :
    ReadPrice d A s z (C*B) := by
  intro L
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hx L) hc)
  rw [readHead_test,readHead_test,Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ (by rw [pow_mul]; positivity)
  rw [Finset.mul_sum]
  exact sum_le_sum fun p _ => h (wordShift L (∏ j, s (p j)))

theorem ReadPrice.add (hx : ReadPrice d A s x B) (hy : ReadPrice d A s y C) :
    ReadPrice d A s (x+y) (2*(B+C)) := by
  intro L
  rw [mul_assoc,add_mul]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (hx L) (hy L)) (by norm_num))
  rw [readHead_test,readHead_test,readHead_test,← sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [← mul_add,mul_left_comm (2:ℝ),← sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by rw [pow_mul]; positivity)
  rw [Finset.mul_sum]
  refine sum_le_sum fun p _ => ?_
  let e := wordShift L (∏ j, s (p j))
  simp only [Pi.add_apply,map_add]
  exact en_add (fun i => e (x i)) (fun i => e (y i))

theorem ReadPrice.tint_le (hx : ReadPrice d A s x B) {u : J → ℝ}
    (hc : 0 ≤ C) (hu : ∀ i, (u i)^2 ≤ C) :
    ReadPrice d A s (tint u x) (C*B) := by
  apply hx.transform hc
  intro L
  simp only [tint,map_smul,smul_eq_mul,en_sum,mul_pow,Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hu i) (sq_nonneg _)

theorem ReadPrice.tint_one (hx : ReadPrice d A s x B) {u : J → ℝ}
    (hu : ∀ i, |u i| ≤ 1) : ReadPrice d A s (tint u x) B := by
  rw [← one_mul B]
  apply hx.tint_le zero_le_one
  intro i
  exact (sq_le_one_iff_abs_le_one _).mpr (hu i)

theorem ReadPrice.scale (hx : ReadPrice d A s x B) {c : ℝ} (hc : |c| ≤ 1) :
    ReadPrice d A s (c • x) B := hx.tint_one (u := fun _ => c) (fun _ => hc)

theorem ReadPrice.sub (hx : ReadPrice d A s x B) (hy : ReadPrice d A s y C) :
    ReadPrice d A s (x-y) (2*(B+C)) := by
  rw [sub_eq_add_neg,← neg_one_smul ℝ y]
  exact hx.add (hy.scale (by norm_num))

end LogRank.Square.Fast.Brook
