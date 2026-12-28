module

public import LogRank.CausalIsometry

/-! A log-sum estimate on arbitrary finite supports. Neither
the joint law nor the two reference weights need full support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paths

open Finset Matrix
variable {X Y I : Type} {n m k r d : ℕ}

open Real
variable [Fintype X] [Fintype Y] {U : X → Y → ℝ}
    {p : X → ℝ} {q : Y → ℝ} {μ : X × Y → ℝ}
    {M : Matrix X Y ℝ}

omit [Fintype Y] in
theorem jensen2 {v : X → ℝ} (hp : Mass p) (hv : ∀ x, 0 ≤ v x)
    (hs : ∀ x, 0 < p x → 0 < v x) :
    (∑ x, p x * (2*log (v x) - 2*log (p x))) ≤ log ((∑ x, v x)^2) := by
  let a := ∑ x, v x
  have ha : 0 < a := by
    obtain ⟨x,hx,he⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := p)
      (by rw [hp.2];exact one_ne_zero)
    exact sum_pos' (fun i _ => hv i) ⟨x,hx,hs x ((hp.1 _).lt_of_ne he.symm)⟩
  calc
    _ ≤ ∑ x, (2/a*v x - 2*p x + 2*log a*p x) := by
      apply sum_le_sum
      intro x _
      rcases (hp.1 x).eq_or_lt with he | hx
      · rw [← he,mul_zero,mul_zero,zero_mul,sub_zero,add_zero]
        exact mul_nonneg (by positivity) (hv x)
      have hh := Real.log_le_sub_one_of_pos (div_pos (hs x hx) (mul_pos hx ha))
      rw [Real.log_div (hs _ hx).ne' (mul_pos hx ha).ne',Real.log_mul hx.ne' ha.ne'] at hh
      have ht := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*p x)
      have he : 2*p x*(v x/(p x*a)-1) = 2/a*v x-2*p x := by field_simp
      rw [he] at ht
      linarith
    _ = _ := by
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← mul_sum,hp.2,Real.log_pow]
      change 2/a*a-2*1+2*log a*1=↑(2:ℕ)*log a
      rw [div_mul_cancel₀ _ ha.ne']
      norm_num

def weight (p : X → ℝ) (q : Y → ℝ) (M : Matrix X Y ℝ) (U : X → Y → ℝ)
    (z : X × Y) := U z.1 z.2 * M z.1 z.2 * (√(p z.1) * √(q z.2))

theorem Iso.log_bound (hu : Iso U) (hp : Mass p) (hq : Mass q) (he : Mass μ)
    (hm : ∀ x y, M x y ^2 ≤ 1)
    (ha : ∀ x y, 0 ≤ U x y * M x y)
    (hs : ∀ x y, 0 < μ (x,y) → 0 < p x ∧ 0 < q y ∧ 0 < U x y * M x y) :
    (∑ z : X × Y, μ z * (log (p z.1) + log (q z.2) - 2*log (μ z) +
      log ((U z.1 z.2 * M z.1 z.2)^2))) ≤ log (M.rank : ℝ) := by
  let v := weight p q M U
  have hv (z) : 0 ≤ v z := mul_nonneg (ha _ _) (by positivity)
  have ht (z : X × Y) (hz : 0 < μ z) : 0 < v z := by
    obtain ⟨h₁,h₂,h₃⟩ := hs z.1 z.2 hz
    exact mul_pos h₃ (mul_pos (sqrt_pos_of_pos h₁) (sqrt_pos_of_pos h₂))
  have hm₁ : (∑ z, v z)^2 ≤ (M.rank : ℝ) := by
    rw [Fintype.sum_prod_type]
    exact hu.scaled hp hq M hm
  have hm₂ : 0 < ∑ z, v z := by
    obtain ⟨z,hz,hz'⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := μ)
      (by rw [he.2];exact one_ne_zero)
    exact sum_pos' (fun z _ => hv z) ⟨z,hz,ht z ((he.1 _).lt_of_ne hz'.symm)⟩
  apply le_trans _ (Real.log_le_log (pow_pos hm₂ 2) hm₁)
  apply le_trans _ (jensen2 he hv ht)
  apply sum_le_sum
  intro z _
  rcases (he.1 z).eq_or_lt with h|h
  · simp [← h]
  obtain ⟨h₁,h₂,h₃⟩ := hs z.1 z.2 h
  unfold v weight
  rw [Real.log_mul h₃.ne' (by positivity),Real.log_mul (by positivity : √(p z.1) ≠ 0)
    (by positivity),Real.log_sqrt h₁.le,Real.log_sqrt h₂.le,Real.log_pow]
  apply le_of_eq
  push_cast
  ring

end LogRank.Paths
