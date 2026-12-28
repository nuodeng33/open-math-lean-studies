module

public import LogRank.FastInvRule

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I : Type} {N n m : ℕ}

def countAt (x : Tape I n) (i : I) := ∑ j, if i = x j then 1 else (0:ℕ)

def mono (x : Tape I n) (g : I → ℂ) := ∏ j, g (x j)

theorem countAt_cons (a i : I) (x : Tape I n) :
    countAt (Match.cons a x) i = (if i = a then 1 else 0) + countAt x i := by
  simp only [countAt,Fin.sum_univ_succ,Match.cons_zero,Match.cons_succ]

theorem countAt_le (x : Tape I n) (i : I) : countAt x i ≤ n := by
  apply le_trans (sum_le_sum (g := fun _ => 1) fun _ _ => by split <;> omega)
  simp

theorem mono_cons (a : I) (x : Tape I n) (g : I → ℂ) :
    mono (Match.cons a x) g = g a * mono x g := by
  simp only [mono,Fin.prod_univ_succ,Match.cons_zero,Match.cons_succ]

theorem mono_perm (x : Tape I n) (g : I → ℂ) (σ : Perm (Fin n)) :
    mono (x ∘ σ) g = mono x g := Equiv.prod_comp σ (fun i => g (x i))

variable [Fintype I]

theorem mono_product (x : Tape I n) (g : I → ℂ) :
    mono x g = ∏ i, g i ^ countAt x i := by
  induction n with
  | zero => simp [mono,countAt]
  | succ n ih =>
    obtain ⟨⟨a,x⟩,rfl⟩ := (prependSlot _ _).surjective x
    change mono (Match.cons a x) g = ∏ i, g i ^ countAt (Match.cons a x) i
    simp only [mono_cons,ih,countAt_cons,pow_add,prod_mul_distrib]
    simp

def wick (N : ℕ) (x : Tape I n) (y : Tape I m) :=
  mean N (fun g => mono x g * conj (mono y g))

theorem wick_product (hn : n ≤ N) (hm : m ≤ N) (x : Tape I n) (y : Tape I m) :
    wick N x y =
      ∏ i, if countAt x i = countAt y i then ((countAt x i).factorial:ℂ) else 0 := by
  simp only [wick,mono_product,map_prod,map_pow,← prod_mul_distrib]
  exact mean_product _ _ (fun i => (countAt_le x i).trans hn)
    (fun i => (countAt_le y i).trans hm)

theorem wick_cons (hn : n+1 ≤ N) (x y : Tape I n) (a : I) :
    wick N (Match.cons a x) (Match.cons a y) =
      (countAt (Match.cons a y) a:ℂ) * wick N x y := by
  rw [wick_product hn hn,wick_product (by omega) (by omega),
    ← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase univ
       (fun i => if countAt x i = countAt y i then ((countAt x i).factorial:ℂ) else 0)
       (mem_univ a),← mul_assoc]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun i hi => ?_)
  · simp only [countAt_cons,ite_true,add_right_inj]
    split
    · next he =>
      rw [he,add_comm (1:ℕ),Nat.factorial_succ,Nat.cast_mul]
    rw [mul_zero]
  · have h := (mem_erase.mp hi).1
    simp only [countAt_cons,h,ite_false,zero_add]

theorem wick_miss (hn : n+1 ≤ N) (x : Tape I n) (y : Tape I (n+1)) (a : I)
    (h : ∀ i, a ≠ y i) : wick N (Match.cons a x) y = 0 := by
  rw [wick_product hn hn]
  apply prod_eq_zero (mem_univ a)
  have he : countAt y a = 0 := by simp [countAt,h]
  rw [he,countAt_cons,ite_eq_left rfl,ite_eq_right (by omega)]

end LogRank.Square.Fast
