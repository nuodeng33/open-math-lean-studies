import SCNumerical

namespace SixCut

def oddSet (t : Slot → ℤ) := Finset.univ.filter (fun i ↦ t i % 2 = 1)

theorem odd_decomp (t : Slot → ℤ) (i : Slot) :
    ∃ k : ℤ, t i = 2*k + bit (oddSet t) i := by
  refine ⟨t i / 2,?_⟩
  simp only [bit,oddSet,Finset.mem_filter,Finset.mem_univ,true_and]
  split <;> omega

theorem edge_parity (t : Slot → ℤ) (b : Slot → Slot → ℤ)
    (he : ∀ i j, ∃ k : ℤ, b i j = 2*k + t i + t j) :
    ∀ i j, ∃ k : ℤ, b i j = 2*k + cut (oddSet t) i j := by
  intro i j
  obtain ⟨u,hu⟩ := odd_decomp t i
  obtain ⟨v,hv⟩ := odd_decomp t j
  obtain ⟨w,hw⟩ := he i j
  refine ⟨w + u + v + bit (oddSet t) i * bit (oddSet t) j,?_⟩
  unfold cut
  linarith

theorem vertex_parity (a : ℤ) (t : Slot → ℤ)
    (he : ∃ k : ℤ, a = 2*k + ∑ i, t i) :
    ∃ k : ℤ, a = 2*k + ((oddSet t).card : ℤ) := by
  obtain ⟨k,hk⟩ := he
  choose u hu using odd_decomp t
  refine ⟨k + ∑ i, u i,?_⟩
  have s := Finset.sum_congr (Eq.refl (Finset.univ : Finset Slot)) (fun i _ ↦ hu i)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,bit_sum] at s
  linarith

theorem classify (a l d s : ℤ) (b : Slot → Slot → ℤ) (t : Slot → ℤ)
    (hA : ∃ k : ℤ, a = 2*k + ∑ i, t i)
    (hB : ∀ i j, ∃ k : ℤ, b i j = 2*k + t i + t j)
    (hL : ∑ i, ∑ j, b i j = 2*(5*a-l))
    (hD : ∑ i, ∑ j, b i j^2 = 2*(a^2-2*d))
    (hN : ∀ i, ∑ j, b i j ≤ a)
    (ha : 1 ≤ a) (hl : l ≤ 10) (hd : 0 ≤ d)
    (hc : l-d ≤ s) (hs : s ≤ 6) :
    a = 3 ∧ l = 6 ∧ d = 0 ∧ s = 6 ∧ (oddSet t).card = 3 ∧ b = cut (oddSet t) := by
  have hp := edge_parity t b hB
  obtain ⟨h₁,h₂⟩ := totals (oddSet t) b hp
  rw [hD] at h₁
  rw [hL,hD] at h₂
  have ht : (oddSet t).card ≤ 6 := by
    simpa only [Fintype.card_fin] using Finset.card_le_univ (oddSet t)
  obtain ⟨ea,el,ed,es,et⟩ := eliminate a l d s (oddSet t).card
    ha (bound_a a l b hL hN) hl hd hc hs (by omega) (by omega)
    (vertex_parity a t hA) (by linarith) (by linarith)
  have et' : (oddSet t).card = 3 := by omega
  refine ⟨ea,el,ed,es,et',equality _ _ hp et' ?_ ?_⟩
  · omega
  · rw [hD,ea,ed]
    norm_num

end SixCut