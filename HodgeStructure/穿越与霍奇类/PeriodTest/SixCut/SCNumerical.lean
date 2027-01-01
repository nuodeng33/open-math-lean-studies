import SCEdges

namespace SixCut

theorem bound_a (a l : ℤ) (b : Slot → Slot → ℤ)
    (hL : ∑ i, ∑ j, b i j = 2*(5*a-l))
    (hN : ∀ i, ∑ j, b i j ≤ a) :
    2*a ≤ l := by
  have hb : ∑ i, ∑ j, b i j ≤ ∑ _i : Slot, a :=
    Finset.sum_le_sum (fun i _ ↦ hN i)
  rw [hL] at hb
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat] at hb
  omega

theorem eliminate (a l d s t : ℤ) (ha : 1 ≤ a) (hh : 2*a ≤ l) (hl : l ≤ 10)
    (hd : 0 ≤ d) (hc : l-d ≤ s) (hs : s ≤ 6) (ht : 0 ≤ t) (ht' : t ≤ 6)
    (hp : ∃ k : ℤ, a = 2*k + t)
    (hu : t*(6-t) ≤ a^2-2*d)
    (hv : 2*(5*a-l) - (a^2-2*d) ≤ t*(6-t)) :
    a = 3 ∧ l = 6 ∧ d = 0 ∧ s = 6 ∧ t = 3 := by
  obtain ⟨k,hk⟩ := hp
  have h₁ : t*(6-t) ≤ 9 := by nlinarith [sq_nonneg (t-3)]
  have h₂ : a ≤ 3 := by
    by_contra hn
    have h₃ : 0 ≤ (a-4)*(5-a) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have h₄ : a = 3 := by
    by_contra hn
    have h₅ : t = 0 ∨ t = 6 ∨ 5 ≤ t*(6-t) := by
      by_cases h : t = 0 ∨ t = 6
      · exact h.elim Or.inl (fun h ↦ Or.inr (Or.inl h))
      · have h₆ : 0 ≤ (t-1)*(5-t) := mul_nonneg (by omega) (by omega)
        exact Or.inr (Or.inr (by nlinarith))
    have h₇ : a^2 ≤ 4 := by nlinarith [show a ≤ 2 by omega]
    rcases h₅ with rfl | rfl | h₅
    · have : a = 2 := by omega
      subst a
      linarith
    · have : a = 2 := by omega
      subst a
      linarith
    · linarith
  subst h₄
  have h₅ : t = 3 := by nlinarith [sq_nonneg (t-3)]
  subst t
  norm_num at hu hv
  exact ⟨rfl,by omega,by omega,by omega,rfl⟩

theorem zero_entries (f : Slot → Slot → ℤ) (hn : ∀ i j, 0 ≤ f i j)
    (h : ∑ i, ∑ j, f i j = 0) : ∀ i j, f i j = 0 := by
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ hn i j))).mp h
  exact fun i j ↦ (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ hn i j)).mp (h1 i (Finset.mem_univ i)) j (Finset.mem_univ j)

theorem equality (s : Finset Slot) (b : Slot → Slot → ℤ)
    (hb : ∀ i j, ∃ t : ℤ, b i j = 2*t + cut s i j)
    (hs : s.card = 3) (h₁ : ∑ i, ∑ j, b i j = 18)
    (h₂ : ∑ i, ∑ j, b i j^2 = 18) :
    b = cut s := by
  have hx (i j : Slot) : 0 ≤ b i j^2 - cut s i j :=
    sub_nonneg.mpr (square_bounds (cut_bit s i j) (hb i j)).1
  have hy (i j : Slot) : 0 ≤ cut s i j - (2*b i j - b i j^2) :=
    sub_nonneg.mpr (square_bounds (cut_bit s i j) (hb i j)).2
  have x := zero_entries _ hx (by simp only [Finset.sum_sub_distrib,h₂,cut_sum,hs]; norm_num)
  have y := zero_entries _ hy (by
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,h₂,h₁,cut_sum,hs]
    norm_num)
  funext i j
  linarith [x i j,y i j]

end SixCut