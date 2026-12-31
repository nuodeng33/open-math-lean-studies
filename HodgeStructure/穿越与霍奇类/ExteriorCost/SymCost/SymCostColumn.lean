import SymCostSingle
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace SymCost

open Finset

variable {n : ℕ}

def Bounded (x : Vec n) := ∀ i, -1 ≤ x i ∧ x i ≤ 1

def Light (b : ℕ) (x : Vec n) : Prop :=
  Bounded x ∧ ∃ S, HasSigns x S ∧ #S ≤ 2 * b

theorem few_constant {x : Vec n} {S : Finset (Vec n)} (hs : HasSigns x S)
    (h₀ : 2 < n) (hc : #S < cut n) (hn : #S < 2*n) : ∃ b, ∀ i, x i = b := by
  obtain ⟨b,i,hi⟩ := orbit_single hs hc
  refine ⟨b,fun j => ?_⟩
  by_cases t : j = i
  · subst j
    by_contra ne
    have ha : fibre x (x i) = {i} := by
      ext j
      by_cases hj : j = i
      · simp [hj]
      · simp [hj,hi j hj,Ne.symm ne]
    have hb : fibre x b = univ \ ({i} : Finset (Fin n)) := by
      ext j
      by_cases hj : j = i
      · simp [hj,ne]
      · simp [hj,hi j hj]
    have hbc : #(fibre x b) = n-1 := by
      rw [hb,card_sdiff_of_subset (subset_univ _)]
      simp
    by_cases h : x i = 0
    · have hz : b ≠ 0 := by simpa only [h] using Ne.symm ne
      have hem : fibre (-x) b = ∅ := by
        ext j
        by_cases hj : j = i
        · simp [hj,h,Ne.symm hz]
        · simp [hi j hj,neg_eq_self,hz]
      have hl := count_both_signs hs b (by rw [hbc,hem,card_empty];omega)
      rw [hbc,Nat.choose_symm (show 1 ≤ n by omega),Nat.choose_one_right] at hl
      omega
    · have hh : #(fibre (-x) (x i)) ≠ 1 := by
        by_cases e : -b = x i
        · have hem : fibre (-x) (x i) = fibre x b := by rw [← e];ext;simp
          rw [hem,hbc]
          omega
        · have hem : fibre (-x) (x i) = ∅ := by
            ext j
            by_cases hj : j = i
            · simp [hj,neg_eq_self,h]
            · simp [hi j hj,e]
          simp [hem]
      have hl := count_both_signs hs (x i) (by rw [ha,card_singleton]; exact Ne.symm hh)
      rw [ha,card_singleton,Nat.choose_one_right] at hl
      omega
  · exact hi j t

variable {τ : Type*}

def cost (x : List (Vec n)) (i : Fin n) : ℚ := (x.map (fun z => z i)).sum

theorem cost_entries (x : List (Vec n)) (i : Fin n) :
    cost x i = ∑ t : Fin x.length, (x.get t) i := by
  simpa [cost] using (Fin.sum_univ_fun_getElem x (fun z => z i)).symm

theorem score_limits (x : List (Vec n)) (h : ∀ a ∈ x, Bounded a) (i : Fin n) :
    -(x.length : ℚ) ≤ cost x i ∧ cost x i ≤ (x.length : ℚ) := by
  rw [cost_entries]
  constructor
  · simpa using (sum_le_sum (s := univ) (fun (t : Fin x.length) _ =>
      (h _ (x.get_mem t) i).1))
  · simpa using (sum_le_sum (s := univ) (fun (t : Fin x.length) _ =>
      (h _ (x.get_mem t) i).2))

theorem baseline {b : ℕ} (hc : 2 * b < cut n) (h₀ : 2 ≤ n)
    (x : Vec n) (h : Light b x) :
    ∃ (z : ℚ) (i : Fin n), -1 ≤ z ∧ z ≤ 1 ∧ ∀ j, j ≠ i → x j = z := by
  obtain ⟨hb,S,hs,hc'⟩ := h
  obtain ⟨z,i,hi⟩ := orbit_single hs (lt_of_le_of_lt hc' hc)
  let j : Fin n := if i.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hj : j ≠ i := by
    intro he
    have hval := congrArg Fin.val he
    unfold j at hval
    split at hval <;> simp only at hval <;> omega
  have he := hb j
  rw [hi j hj] at he
  exact ⟨z,i,he.1,he.2,hi⟩

theorem one_column (s : Finset τ) (M : ℚ) (x : τ → Vec n)
    (z : τ → ℚ) (a : τ → Fin n)
    (hu : ∀ t ∈ s, ∀ i, x t i ≤ 1)
    (he : ∀ t ∈ s, ∀ i, i ≠ a t → x t i = z t)
    {i : Fin n} (hi : M ≤ ∑ t ∈ s, x t i) :
    M - ∑ t ∈ s, z t ≤ ∑ t ∈ s with a t = i, (1 - z t) := by
  calc
    _ ≤ (∑ t ∈ s, x t i) - ∑ t ∈ s, z t := by linarith
    _ = ∑ t ∈ s, (x t i - z t) := (sum_sub_distrib _ _).symm
    _ = ∑ t ∈ s with a t = i, (x t i - z t) := by
      symm
      exact sum_subset (filter_subset _ _) (fun t ht hni => by
        have hai : i ≠ a t := fun h => hni (mem_filter.mpr ⟨ht,h.symm⟩)
        simp [he t ht i hai])
    _ ≤ _ := sum_le_sum (fun t ht => by
      linarith [hu t (mem_filter.mp ht).1 i])

theorem many_columns (s : Finset τ) (P : Finset (Fin n)) (M : ℚ)
    (x : τ → Vec n) (z : τ → ℚ) (a : τ → Fin n)
    (hu : ∀ t ∈ s, ∀ i, x t i ≤ 1)
    (he : ∀ t ∈ s, ∀ i, i ≠ a t → x t i = z t)
    (hz : ∀ t ∈ s, -1 ≤ z t ∧ z t ≤ 1)
    (hi : ∀ i ∈ P, M ≤ ∑ t ∈ s, x t i) :
    (#P : ℚ) * (M - ∑ t ∈ s, z t) ≤ (#s : ℚ) - ∑ t ∈ s, z t ∧
    ∀ i ∈ P, M - ∑ t ∈ s, z t ≤ 2 * (#(s.filter (fun t => a t = i)) : ℚ) := by
  have H (i : Fin n) (h : i ∈ P) := one_column s M x z a hu he (hi i h)
  constructor
  · have hh := sum_le_sum H
    rw [sum_fiberwise_eq_sum_filter] at hh
    have ht : ∑ t ∈ s with a t ∈ P, (1 - z t) ≤ ∑ t ∈ s, (1 - z t) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i h _ => sub_nonneg.mpr (hz i h).2
    have hb := hh.trans ht
    rw [sum_const,nsmul_eq_mul,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at hb
    exact hb
  · intro i hip
    have ht := sum_le_card_nsmul (s.filter (fun t => a t = i)) (fun t => 1 - z t) 2
      (fun t h => by linarith [(hz t (mem_filter.mp h).1).1])
    rw [nsmul_eq_mul,mul_comm] at ht
    exact (H i hip).trans ht

theorem many_counts (s : Finset τ) (P : Finset (Fin n)) (a : τ → Fin n)
    (m : ℕ) (h : ∀ i ∈ P, m ≤ #(s.filter (fun t => a t = i))) :
    #P * m ≤ #(s.filter (fun t => a t ∈ P)) := by
  have hb := sum_le_sum h
  rw [sum_const, smul_eq_mul, sum_card_fiberwise_eq_card_filter] at hb
  exact hb

end SymCost
