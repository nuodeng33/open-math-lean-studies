module

public import LogRank.BrookPoly
public import LogRank.BrookNorm

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {I J : Type} [Fintype I] {d k m n : ℕ} {F G : FieldOf I}

theorem wick_degree (hn : n ≤ d) (hm : m ≤ d)
    (hne : n ≠ m) (x : Tape I n) (y : Tape I m) : wick d x y = 0 := by
  have he {k : ℕ} (z : Tape I k) : ∑ i, countAt z i = k := by
    unfold countAt
    rw [sum_comm]
    simp
  have ho : ¬ ∀ i, countAt x i = countAt y i := by
    intro h
    apply hne
    rw [← he x,← he y]
    exact sum_congr rfl fun i _ => h i
  push Not at ho
  obtain ⟨i,hi⟩ := ho
  rw [wick_product hn hm]
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem bracket_wick (d : ℕ) (U : Tape I n → ℝ) (V : Tape I m → ℝ) :
    bracket d (poly U) (poly V) =
      (∑ x, (U x:ℂ) * ∑ y, (V y:ℂ) * wick d x y).re := by
  have he (g : I → ℂ) : poly U g * conj (poly V g) =
      ∑ x, (U x:ℂ) * ∑ y, (V y:ℂ) * (mono x g * conj (mono y g)) := by
    simp only [poly,map_sum,map_mul,Complex.conj_ofReal]
    rw [sum_mul_sum]
    simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hm : bracket d (poly U) (poly V) =
      (mean d (fun g => poly U g * conj (poly V g))).re := by
    simp only [bracket,mean,Complex.re_sum,Complex.re_ofReal_mul]
  rw [hm]
  simp only [he,mean_sum,mean_mul,wick]

theorem bracket_poly_zero {U : Tape I n → ℝ} {V : Tape I m → ℝ}
    (hn : n ≤ d) (hm : m ≤ d) (hne : n ≠ m) :
    bracket d (poly U) (poly V) = 0 := by
  simp only [bracket_wick,wick_degree hn hm hne,mul_zero,sum_const_zero,Complex.zero_re]

theorem bracket_poly_right {U V : Tape I n → ℝ}
    (hn : n ≤ d) (hv : Invariant V) :
    bracket d (poly U) (poly V) = (n.factorial:ℝ) * (U ⬝ᵥ V) := by
  rw [bracket_wick]
  have he : (∑ x, (U x:ℂ) * ∑ y, (V y:ℂ) * wick d x y) =
      (((n.factorial:ℝ) * (U ⬝ᵥ V):ℝ):ℂ) := by
    simp only [wick_eval hn hv,dotProduct,Complex.ofReal_mul,Complex.ofReal_sum,
      Complex.ofReal_natCast,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [he,Complex.ofReal_re]

theorem bracket_poly {U V : Tape I n → ℝ}
    (hn : n ≤ d) (_hu : Invariant U) (hv : Invariant V) :
    bracket d (poly U) (poly V) = (n.factorial:ℝ) * (U ⬝ᵥ V) :=
  bracket_poly_right hn hv

end LogRank.Square.Fast.Brook
