import BandOriented

noncomputable section
open Finset
namespace Band
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem halfOverlap {u : ι → κ → ℝ} {E : ℝ}
    (hc : Simplex u E) (he : 0 < E) (hn : (Fintype.card ι : ℝ) * E = 1)
    (x : κ → ℝ) (s : Finset ι)
    (hm : ∀ i ∈ s, dot (u i) x = -E)
    (ho : ∀ i, dot (u i) x ≤ E) :
    2 * s.card ≤ Fintype.card ι := by
  classical
  have h : (∑ i, dot (u i) x) + (∑ i, if i ∈ s then 2*E else 0) ≤
      ∑ _ : ι, E := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    by_cases e : i ∈ s
    · rw [ite_eq_left e, hm i e]; linarith
    · rw [ite_eq_right e, add_zero]; exact ho i
  rw [zeroColumn hc hn,zero_add,← sum_filter] at h
  simp only [filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul, card_univ] at h
  have hh : ((2*s.card : ℕ) : ℝ) ≤ (Fintype.card ι : ℝ) := by
    apply le_of_mul_le_mul_right _ he
    push_cast
    linarith only [h]
  exact_mod_cast hh

theorem clash {u : ι → κ → ℝ} {E : ℝ}
    (hc : Simplex u E) (he : 0 < E) (hn : (Fintype.card ι : ℝ) * E = 1)
    (x : κ → ℝ) (s : Finset ι)
    (hm : ∀ i ∈ s, dot (u i) x = -E)
    (ho : ∀ i, dot (u i) x ≤ E)
    (d : ℕ) (ht : Fintype.card ι ≤ s.card + d) (hd : 2*d < Fintype.card ι) : False := by
  have := halfOverlap hc he hn x s hm ho
  omega

end Band
