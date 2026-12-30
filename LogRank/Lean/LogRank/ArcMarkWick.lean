module

public import LogRank.FastInvPrefix

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I : Type} [Fintype I] {N k l h : ℕ}

def cpoly (T : Tape I k → ℂ) (g : I → ℂ) : ℂ :=
  ∑ x, T x * mono x g

theorem count_sum (x : Tape I k) : ∑ i, countAt x i = k := by
  rw [show (∑ i, countAt x i) = ∑ i, ∑ j, if i = x j then 1 else (0:ℕ) by rfl,
    sum_comm]
  simp

theorem wick_off (hk : k ≤ N) (hl : l ≤ N) (hne : k ≠ l)
    (x : Tape I k) (y : Tape I l) : wick N x y = 0 := by
  have he : ¬ ∀ i, countAt x i = countAt y i := by
    intro h
    exact hne ((count_sum x).symm.trans ((congrArg (fun f => ∑ i, f i)
      (funext h)).trans (count_sum y)))
  push Not at he
  obtain ⟨i,hi⟩ := he
  rw [wick_product hk hl]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem wick_complex (hk : k ≤ N) (T : Tape I k → ℂ)
    (ht : ∀ x (σ : Perm (Fin k)), T (x ∘ σ) = T x) (x : Tape I k) :
    ∑ y, T y * wick N x y = (k.factorial:ℂ) * T x := by
  have hr := wick_eval hk (F := fun y => (T y).re)
    (fun y σ => congrArg Complex.re (ht y σ)) x
  have hi := wick_eval hk (F := fun y => (T y).im)
    (fun y σ => congrArg Complex.im (ht y σ)) x
  conv_rhs => rw [← Complex.re_add_im (T x),mul_add,← mul_assoc,← hr,← hi]
  rw [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  conv_lhs => rw [← Complex.re_add_im (T y)]
  ring

theorem cpoly_pair (N : ℕ) (T : Tape I k → ℂ) (U : Tape I l → ℂ) :
    mean N (fun g => cpoly T g * conj (cpoly U g)) =
      ∑ x, T x * ∑ y, conj (U y) * wick N x y := by
  have he (g : I → ℂ) : cpoly T g * conj (cpoly U g) =
      ∑ x, T x * ∑ y, conj (U y) * (mono x g * conj (mono y g)) := by
    simp only [cpoly,map_sum,map_mul]
    rw [sum_mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [he,mean_sum,mean_mul,wick]

theorem cpoly_sq (hk : k ≤ N) (T : Tape I k → ℂ)
    (ht : ∀ x (σ : Perm (Fin k)), T (x ∘ σ) = T x) :
    mean N (fun g => cpoly T g * conj (cpoly T g)) =
      (((k.factorial:ℝ) * ∑ x, Complex.normSq (T x) : ℝ):ℂ) := by
  rw [cpoly_pair N]
  have hc := wick_complex hk (fun y => conj (T y))
    (fun y σ => congrArg (starRingEnd ℂ) (ht y σ))
  simp only [hc,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_sum,
    ← Complex.mul_conj,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem cpoly_all (hk : k ≤ N) (T : (j : ℕ) → Tape I j → ℂ)
    (ht : ∀ j x (σ : Perm (Fin j)), T j (x ∘ σ) = T j x) :
    sqMean N (fun g => ∑ j ∈ range (k+1), cpoly (T j) g) =
      ∑ j ∈ range (k+1), (j.factorial:ℝ) * ∑ x, Complex.normSq (T j x) := by
  apply Complex.ofReal_injective
  simp only [sqMean,Complex.ofReal_sum,Complex.ofReal_mul,← Complex.mul_conj]
  change mean N (fun g => (∑ j ∈ range (k+1), cpoly (T j) g) *
    conj (∑ j ∈ range (k+1), cpoly (T j) g)) = _
  have hf {A : Type} (s : Finset A) (X : A → (I → ℂ) → ℂ) :
      mean N (fun g => ∑ i ∈ s, X i g) = ∑ i ∈ s, mean N (X i) := by
    simp only [mean,mul_sum]
    rw [sum_comm]
  simp only [map_sum,sum_mul_sum,hf]
  refine sum_congr rfl fun i hi => ?_
  have hi' := (Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hk
  rw [sum_eq_single_of_mem i hi]
  · simpa only [Complex.ofReal_mul,Complex.ofReal_sum,← Complex.mul_conj] using
      cpoly_sq hi' (T i) (ht i)
  intro j hj hji
  have hj' := (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans hk
  simp only [cpoly_pair N,wick_off hi' hj' hji.symm,mul_zero,sum_const_zero]

theorem cpoly_lower (hh : h ≤ k) (hk : k ≤ N) (T : (j : ℕ) → Tape I j → ℂ)
    (ht : ∀ j x (σ : Perm (Fin j)), T j (x ∘ σ) = T j x) :
    (∑ x, Complex.normSq (T h x)) ≤
      sqMean N (fun g => ∑ j ∈ range (k+1), cpoly (T j) g) := by
  rw [cpoly_all hk T ht]
  have hnn (i : ℕ) := sum_nonneg (s := univ) fun x _ => Complex.normSq_nonneg (T i x)
  have hf : 1 ≤ (h.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos h
  exact (le_mul_of_one_le_left (hnn h) hf).trans
    (single_le_sum (fun i _ => mul_nonneg (Nat.cast_nonneg i.factorial) (hnn i))
      (mem_range.mpr (Nat.lt_succ_of_le hh)))

end LogRank.Square.Fast.Arc
