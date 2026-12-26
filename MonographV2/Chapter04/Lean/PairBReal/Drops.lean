module

public import PairBReal.Sufficient
public import Mathlib.Algebra.Polynomial.Reverse

/-! PAIR-CHARTS. The additive second, third and fifth logarithmic drops for the B core. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

variable {p : Base} {u v : Four} {y : Data}
  {f g G D : ℝ[X]} {a b c d e h j k : ℝ}

def drop5 (f : ℝ[X]) (n : ℕ) := f.coeff (n-5)-f.coeff (n-2)*f.coeff (n-3)

def quartD (G D : ℝ[X]) := 2*D.coeff 10-G.coeff 18
def quartE (G D : ℝ[X]) := 2*D.coeff 9-G.coeff 17

def HeadOK (G D : ℝ[X]) := 2*drop5 D 12-drop5 G 20 = -quartD G D*quartE G D

lemma reflected_product {m n k : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hk : k ≤ m+n) :
    (f*g).coeff (m+n-k) = ∑ i ∈ Finset.range (k+1),
      (reflect m f).coeff i * (reflect n g).coeff (k-i) := by
  have he := coeff_reflect (m+n) (f*g) k
  rw [revAt_le hk,reflect_mul f g hf hg,coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at he
  exact he.symm

lemma core_drops (p : Base) :
    (core p).coeff 18 = (T p).coeff 10 + (H p).coeff 6 ∧
    (core p).coeff 17 = (T p).coeff 9 + (H p).coeff 5 ∧
    drop5 (core p) 20 = drop5 (T p) 12 + drop5 (H p) 8 := by
  have hf := T_head p
  have hg := H_head p
  have h₁ : (T p).coeff 11 = 0 := hf.center
  have h₂ : (H p).coeff 7 = 0 := hg.center
  have rev : ∀ (n i : ℕ), revAt n i = if i ≤ n then n-i else i := fun _ _ => rfl
  have h : (core p).coeff 18 = (T p).coeff 10 + (H p).coeff 6 := by
    rw [core,reflected_product (k := 2) hf.degree.le hg.degree.le (by decide)]
    norm_num [Finset.sum_range_succ,coeff_reflect,rev,h₁,h₂,hf.top,hg.top]
    ring
  have h' : (core p).coeff 17 = (T p).coeff 9 + (H p).coeff 5 := by
    rw [core,reflected_product (k := 3) hf.degree.le hg.degree.le (by decide)]
    norm_num [Finset.sum_range_succ,coeff_reflect,rev,h₁,h₂,hf.top,hg.top]
    ring
  refine ⟨h,h',?_⟩
  norm_num [drop5,h,h']
  rw [core,reflected_product (k := 5) hf.degree.le hg.degree.le (by decide)]
  norm_num [Finset.sum_range_succ,coeff_reflect,rev,h₁,h₂,hf.top,hg.top]
  ring

lemma pivot_drops (p : Base) :
    (T p).coeff 10 = (H p).coeff 6 + p 0 ∧
    (T p).coeff 9 = (H p).coeff 5 + p 1 ∧
    drop5 (T p) 12 = drop5 (H p) 8 - p 0*p 1 := by
  have he : H p*L p = H p*X^4 + C (p 0)*(H p*X^2) + C (p 1)*(H p*X) := by
    simp only [L,quart];ring
  have hcap := omega_cap p
  have ht := (H_head p).top
  norm_num [drop5,T,he,coeff_mul_X_pow',coeff_mul_X,coeff_eq_zero_of_natDegree_lt
    (hcap.trans_lt (by decide : 6 < 10)),coeff_eq_zero_of_natDegree_lt
    (hcap.trans_lt (by decide : 6 < 9)),coeff_eq_zero_of_natDegree_lt
    (hcap.trans_lt (by decide : 6 < 7)),(H_head p).coeff_zero (by decide : 8 < 9),
    H_seventh,ht]
  ring

end
end MultiplicationBudget.PairBReal
