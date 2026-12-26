module

public import PairCReal.Definitions
public import Mathlib.Algebra.Polynomial.Reverse

/-! PAIR-CHARTS. The three logarithmic drops and fourth ordinary drop of a squared centered twelve. -/
@[expose] public section
namespace MultiplicationBudget.PairCReal
open Filter Topology Set ABCCommon Polynomial PairC PairPrefix
noncomputable section

variable {p : Base} {a : Aux} {N : Six} {x u v : Four} {y : Data}
  {f g P D : ℝ[X]} {b c d e h j : ℝ}

lemma reflected_product {m n k : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hk : k ≤ m+n) :
    (f*g).coeff (m+n-k) = ∑ i ∈ Finset.range (k+1),
      (reflect m f).coeff i * (reflect n g).coeff (k-i) := by
  have he := coeff_reflect (m+n) (f*g) k
  rw [revAt_le hk,reflect_mul f g hf hg,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  exact he.symm

lemma square_drops (hf : Head 12 f) :
    (f^2).coeff 22 = 2*f.coeff 10 ∧
    (f^2).coeff 21 = 2*f.coeff 9 ∧
    (f^2).coeff 20 = (f.coeff 10)^2+2*f.coeff 8 ∧
    (f^2).coeff 19 = 2*(f.coeff 7+f.coeff 10*f.coeff 9) := by
  have h : f.coeff 11 = 0 := hf.center
  have rev : ∀ (i : ℕ), revAt 12 i = if i ≤ 12 then 12-i else i := fun _ => rfl
  rw [sq]
  refine ⟨?_,?_,?_,?_⟩
  · rw [reflected_product (k := 2) hf.degree.le hf.degree.le (by decide)]
    norm_num [Finset.sum_range_succ,coeff_reflect,rev,h,hf.top]
    ring
  · rw [reflected_product (k := 3) hf.degree.le hf.degree.le (by decide)]
    norm_num [Finset.sum_range_succ,coeff_reflect,rev,h,hf.top]
    ring
  · rw [reflected_product (k := 4) hf.degree.le hf.degree.le (by decide)]
    norm_num [Finset.sum_range_succ,coeff_reflect,rev,h,hf.top]
    ring
  rw [reflected_product (k := 5) hf.degree.le hf.degree.le (by decide)]
  norm_num [Finset.sum_range_succ,coeff_reflect,rev,h,hf.top]
  ring

end
end MultiplicationBudget.PairCReal
