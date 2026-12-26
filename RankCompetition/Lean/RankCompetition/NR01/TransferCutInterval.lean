module

public import RankCompetition.NR01.TransferCutImage

/-! Any nonnegative partial product of rank at most two can
be represented by two terms, by normalizing the rows into an
affine interval. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Cuts
open RankCompetition.NR01.Odd Odd.Gon Fibers

variable {n r : ℕ} {L : Submodule ℝ (Fin n → ℝ)}

lemma factor_segment (a : Fin n → ℝ) (b v : Fin n → ℝ)
    (h : ∀ i j, 0 ≤ (b + a i • v) j) :
    Factors (fun i => b + a i • v) 2 := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl he => exact (empty_factors (fun i => (he.false i).elim)).pad (by omega)
  | inr he =>
    obtain ⟨x,_,hl⟩ := univ.exists_min_image a univ_nonempty
    obtain ⟨y,_,hu⟩ := univ.exists_max_image a univ_nonempty
    have hh (i) : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ a i = (1-t)*a x+t*a y := by
      have h₁ := hl i (mem_univ i)
      have h₂ := hu i (mem_univ i)
      rcases (h₁.trans h₂).eq_or_lt with hxy|hxy
      · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
      have hp := sub_pos.mpr hxy
      refine ⟨(a i-a x)/(a y-a x),div_nonneg (sub_nonneg.mpr h₁) hp.le,
        (div_le_one hp).mpr (by linarith),?_⟩
      field_simp
      ring
    choose t ht ht' ha using hh
    refine ⟨fun i => ![1-t i,t i], ![b + a x • v,b + a y • v],?_,?_,?_⟩
    · intro i k
      fin_cases k
      · exact sub_nonneg.mpr (ht' i)
      exact ht i
    · intro k j
      fin_cases k
      · exact h x j
      exact h y j
    intro i j
    simp [Fin.sum_univ_succ]
    rw [ha i]
    ring

lemma factor_normal (M : Fin n → Fin n → ℝ) (hm : ∀ i, M i ∈ L)
    (hp : ∀ i j, 0 ≤ M i j) (h₁ : ∀ i, weightSum n (M i) = 1)
    (hd : finrank ℝ L ≤ 2) : Factors M 2 := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl he => exact (empty_factors (fun i => (he.false i).elim)).pad (by omega)
  | inr he =>
    obtain ⟨i⟩ := he
    let K := L ⊓ (weightSum n).ker
    have h : K < L := by
      refine lt_of_le_not_ge inf_le_left ?_
      intro hu
      exact one_ne_zero ((h₁ i).symm.trans (LinearMap.mem_ker.mp (hu (hm i)).2))
    have hd' := Submodule.finrank_lt_finrank_of_lt h
    obtain ⟨v,hv⟩ := finrank_le_one_iff.mp (show finrank ℝ K ≤ 1 by omega)
    have hx (j) : M j - M i ∈ K :=
      ⟨L.sub_mem (hm j) (hm i),LinearMap.mem_ker.mpr (by rw [map_sub,h₁,h₁,sub_self])⟩
    have hy (j) : ∃ t : ℝ, M j = M i + t • v.val := by
      obtain ⟨t,ht⟩ := hv ⟨_,hx j⟩
      have he : t • v.val = M j - M i := congrArg Subtype.val ht
      exact ⟨t,by rw [he];abel⟩
    choose a ha using hy
    have ht : Factors (fun j => M i + a j • v.val) 2 :=
      factor_segment a _ _ (fun j k => by rw [← ha];exact hp j k)
    rwa [← (funext ha : M = fun j => M i + a j • v.val)] at ht

lemma two_terms (M : Fin n → Fin n → ℝ) (hm : ∀ i, M i ∈ L)
    (hp : ∀ i j, 0 ≤ M i j) (hd : finrank ℝ L ≤ 2) : Factors M 2 := by
  let t := fun i => weightSum n (M i)
  have ht (i) : 0 ≤ t i := sum_nonneg (s := univ) fun j _ => hp i j
  by_cases h : ∃ j, 0 < t j
  case neg =>
    apply Factors.pad _ (show 0 ≤ 2 by omega)
    apply empty_factors
    intro i j
    have hu := weight_eq_zero (hp i) (le_antisymm (le_of_not_gt (fun e => h ⟨i,e⟩)) (ht i))
    rw [hu]
    rfl
  obtain ⟨k,hk⟩ := h
  let g := fun i => if t i = 0 then k else i
  have hg (i) : 0 < t (g i) := by
    unfold g
    split
    · exact hk
    exact (ht i).lt_of_ne (Ne.symm (by assumption))
  let N := fun i => (t (g i))⁻¹ • M (g i)
  have hh (i) : M i = t i • N i := by
    by_cases e : t i = 0
    · rw [e,zero_smul]
      exact weight_eq_zero (hp i) e
    simp [N,g,e]
  have hN : Factors N 2 := by
    apply factor_normal _ (fun i => L.smul_mem _ (hm (g i))) _ _ hd
    · exact fun i j => mul_nonneg (inv_pos.mpr (hg i)).le (hp _ _)
    intro i
    change weightSum n ((t (g i))⁻¹ • M (g i)) = 1
    rw [map_smul,smul_eq_mul]
    exact inv_mul_cancel₀ (hg i).ne'
  obtain ⟨u,v,hu,hv,he⟩ := hN
  refine ⟨fun i j => t i * u i j,v,fun i j => mul_nonneg (ht i) (hu _ _),hv,?_⟩
  intro i j
  simp only [hh i,Pi.smul_apply,smul_eq_mul,he,mul_sum,mul_assoc]

end RankCompetition.NR01.Transfer.Cuts
