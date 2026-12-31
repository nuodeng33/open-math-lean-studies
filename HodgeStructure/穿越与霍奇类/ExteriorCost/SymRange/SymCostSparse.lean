import SymCostContinuous

namespace SymCost
open Finset

variable {τ : Type*} {n t A B r k b : ℕ} {P : Finset (Fin n)}

theorem thin {x : Vec n} (ht : Threshold n t b) (hn : t<n) (h : Light b x) :
    ∃ (z : ℚ) (E : Finset (Fin n)), -1 ≤ z ∧ z ≤ 1 ∧ #E ≤ t ∧ ∀ i ∉ E, x i = z := by
  obtain ⟨hx,S,hs,hc⟩ := h
  obtain ⟨z,hz⟩ := orbit_many hs hc ht
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<#(fibre x z) by omega)
  have hi' := hx i
  rw [mem_fibre.mp hi] at hi'
  refine ⟨z,(fibre x z)ᶜ,hi'.1,hi'.2,?_,?_⟩
  · rw [card_compl,Fintype.card_fin]
    omega
  · simp

theorem thin_rows (s : Finset τ) (P : Finset (Fin n)) (m : ℚ)
    (x : τ → Vec n) (z : τ → ℚ) (E : τ → Finset (Fin n))
    (hu : ∀ a ∈ s, ∀ i, x a i ≤ 1) (he : ∀ a ∈ s, ∀ i ∉ E a, x a i = z a)
    (hz : ∀ a ∈ s, -1 ≤ z a ∧ z a ≤ 1) (hc : ∀ a ∈ s, #(E a) ≤ t)
    (hi : ∀ i ∈ P, m ≤ ∑ a ∈ s, x a i) :
    (#P : ℚ)*(m - ∑ a ∈ s, z a) ≤ t*((#s : ℚ) - ∑ a ∈ s, z a) ∧
    ∀ i ∈ P, m - ∑ a ∈ s, z a ≤ 2*(#(s.filter (fun a => i ∈ E a)):ℚ) := by
  have hi' (i : Fin n) (hip : i ∈ P) :
      m - ∑ a ∈ s, z a ≤ ∑ a ∈ s, if i ∈ E a then 1-z a else 0 := by
    refine (sub_le_sub (hi i hip) le_rfl).trans ?_
    · rw [← sum_sub_distrib]
      apply sum_le_sum
      intro a ha
      split
      · exact sub_le_sub (hu _ ha _) le_rfl
      · rw [he a ha i (by assumption),sub_self]
  constructor
  · have hl := sum_le_sum hi'
    rw [sum_const,nsmul_eq_mul,sum_comm] at hl
    have hs (a : τ) (ha : a ∈ s) :
        (∑ i ∈ P, if i ∈ E a then 1-z a else 0) ≤ t*(1-z a) := by
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have hh : #(P.filter (fun i => i ∈ E a)) ≤ t :=
        (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (hc _ ha)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (sub_nonneg.mpr (hz _ ha).2)
    have htotal := sum_le_sum hs
    rw [← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at htotal
    exact hl.trans htotal
  · intro i hip
    have hl := hi' i hip
    rw [← sum_filter] at hl
    have hhi := sum_le_card_nsmul (s.filter (fun a => i ∈ E a)) (fun a => 1-z a) 2
      (fun a ha => by linarith only [(hz a (mem_filter.mp ha).1).1])
    rw [nsmul_eq_mul,mul_comm] at hhi
    exact hl.trans hhi

theorem count_sparse (s : Finset τ) (P : Finset (Fin n)) (E : τ → Finset (Fin n))
    (hc : ∀ a ∈ s, #(E a) ≤ t)
    (p q : ℕ) (h₁ : ∀ i ∈ P, p ≤ #(s.filter (fun a => i ∈ E a)))
    (h₂ : ∀ i ∈ Pᶜ, q ≤ #(s.filter (fun a => i ∈ E a))) :
    #P*p + #Pᶜ*q ≤ t*#s := by
  have h := Nat.add_le_add (sum_le_sum h₁) (sum_le_sum h₂)
  rw [sum_const,sum_const,smul_eq_mul,smul_eq_mul,sum_add_sum_compl] at h
  have he : ∑ i, #(s.filter (fun a => i ∈ E a)) = ∑ a ∈ s, #(E a) := by
    simp_rw [card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    simp only [← sum_filter,filter_mem_eq_inter,univ_inter]
  rw [he] at h
  have hm := sum_le_sum hc
  rw [sum_const,smul_eq_mul,mul_comm] at hm
  exact h.trans hm

end SymCost
