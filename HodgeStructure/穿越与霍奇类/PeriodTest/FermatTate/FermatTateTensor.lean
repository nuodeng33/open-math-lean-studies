import FermatTatePeak

namespace FermatTate
noncomputable section

def cut (a b x : ℕ) : ℤ := if x = a then 1 else if x = b then -1 else 0

def prodTest {n : ℕ} (L : Fin n → Fin 6 → ℕ) (s : Fin 6 → ℤ)
    (a b : Fin n → ℕ) (k : Fin 6) : ℤ :=
  s k * ∏ j, cut (a j) (b j) (L j k)

def Probe {n : ℕ} (L : Fin n → Fin 6 → ℕ) (s : Fin 6 → ℤ) : Prop :=
  ∃ a b c : Fin n → ℕ, (∀ i, a i ≠ b i ∧ b i ≠ c i ∧ c i ≠ a i) ∧
    (6 ∣ ∑ k, prodTest L s a b k) ∧ (∑ k, prodTest L s a b k) ≠ 0 ∧
    ∀ i, 6 ∣ ∑ k, prodTest L s a (Function.update b i (c i)) k

theorem prod_bound {n : ℕ} (L : Fin n → Fin 6 → ℕ) (s : Fin 6 → ℤ)
    (hs : ∀ k, Sign (s k)) (a b : Fin n → ℕ) (k : Fin 6) :
    Bounded (prodTest L s a b k) := by
  have h (S : Finset (Fin n)) : Bounded (∏ j ∈ S, cut (a j) (b j) (L j k)) := by
    induction S using Finset.induction_on with
    | empty => simp [Bounded]
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi]
      unfold Bounded at *
      simp only [cut] at *
      split_ifs <;> omega
  have hu := h Finset.univ
  unfold prodTest
  unfold Bounded at *
  rcases hs k with e | e <;> rw [e] <;> omega


theorem probe_pair {n : ℕ} (L : Fin n → Fin 6 → ℕ) (s : Fin 6 → ℤ)
    (a b : Fin n → ℕ) (h : ∀ k, Sign (prodTest L s a b k))
    (i : Fin n) (k : Fin 6) : L i k = a i ∨ L i k = b i := by
  by_contra! hn
  have hx := h k
  unfold prodTest at hx
  rw [Finset.prod_eq_zero (Finset.mem_univ i)
    (by simp [cut,hn.1,hn.2]),mul_zero] at hx
  rcases hx with e|e <;> omega

theorem cut_replace {n : ℕ} (L : Fin n → Fin 6 → ℕ) (s : Fin 6 → ℤ)
    (a b : Fin n → ℕ) (h : ∀ k, Sign (prodTest L s a b k))
    (i : Fin n) (c : ℕ) (hc : b i ≠ c) (k : Fin 6) :
    prodTest L s a (Function.update b i c) k =
      if L i k = a i then prodTest L s a b k else 0 := by
  by_cases H : L i k = a i
  · rw [ite_eq_left_iff.mpr (fun he => (he H).elim)]
    unfold prodTest
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    by_cases e : j = i
    · subst j
      simp [cut,H]
    · rw [Function.update_of_ne e]
  · rw [ite_eq_right H]
    have hb := (probe_pair L s a b h i k).resolve_left H
    unfold prodTest
    rw [Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [cut,H,show L i k ≠ c from ne_of_eq_of_ne hb hc]),mul_zero]


theorem six_mask (x : Fin 6 → ℕ) (a : ℕ) (z : ℤ) (hz : Sign z)
    (hd : 6 ∣ ∑ k, if x k = a then z else 0) :
    ∀ k, x k = a ↔ x 0 = a := by
  let S := Finset.univ.filter (fun k => x k = a)
  have h : 6 ∣ (S.card : ℤ) := by
    rw [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hd
    change 6 ∣ (S.card : ℤ)*z at hd
    rcases hz with e|e <;> simpa [e] using hd
  have hu : S ⊆ Finset.univ := Finset.subset_univ _
  have he : S.card ≤ 6 := by simpa using Finset.card_le_card hu
  have hc : S = ∅ ∨ S = Finset.univ := by
    rcases show S.card = 0 ∨ S.card = 6 by omega with e | e
    · exact Or.inl (Finset.card_eq_zero.mp e)
    · exact Or.inr (Finset.eq_of_subset_of_card_le hu (by simp [e]))
  intro k
  have H : k ∈ S ↔ (0 : Fin 6) ∈ S := by rcases hc with h' | h' <;> simp [h']
  simpa [S] using H

theorem all_digits {n : ℕ} (L : Fin n → Fin 6 → ℕ) (s : Fin 6 → ℤ)
    (hs : ∀ k, Sign (s k)) (p : Probe L s) :
    ∀ k, s k = s 0 ∧ ∀ i, L i k = L i 0 := by
  obtain ⟨a,b,c,hc,hd,hn,hu⟩ := p
  have e := six_peak (prodTest L s a b) (prod_bound L s hs a b) hd hn
  have hp : ∀ k, Sign (prodTest L s a b k) := fun k => (e k).2
  have hm (i) (k) : L i k = L i 0 := by
    have h := hu i
    simp_rw [cut_replace L s a b hp i _ (hc i).2.1] at h
    have h' : 6 ∣ ∑ j, if L i j = a i then prodTest L s a b 0 else 0 := by
      convert h using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [(e j).1]
    have h'' := six_mask (L i) _ _ (hp 0) h' k
    have h1 := probe_pair L s a b hp i k
    have h2 := probe_pair L s a b hp i 0
    omega
  intro k
  refine ⟨?_, fun i => hm i k⟩
  have h0 : ∏ i, cut (a i) (b i) (L i 0) ≠ 0 := by
    by_contra hz
    have h := hp 0
    unfold prodTest at h
    rw [hz,mul_zero] at h
    rcases h with e' | e' <;> omega
  apply mul_right_cancel₀ h0
  have eq := (e k).1
  unfold prodTest at eq
  simp_rw [fun i => hm i k] at eq
  exact eq

end
end FermatTate
