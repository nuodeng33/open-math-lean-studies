module

public import RankCompetition.NR01.TransferLinearHeight

/-! Count changes of one summand by its number of nonnegative
terms. Both orders and the antichain estimate apply. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open Feedback

variable {n : ℕ} {M : Fin n → Fin n → ℝ}

theorem LinearPart.count (h : LinearPart M) (hn : 3 ≤ n)
    {I : Type*} [Fintype I] {u : Fin n → I → ℝ} {v : I → Fin n → ℝ}
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, M i j = ∑ k, u i k * v k j) :
    (changes M).card ≤ places (Fintype.card I) := by
  obtain ⟨f,hf,hf'⟩ := h.objective hn
  choose a b hab using hf'
  let g (i : Fin n) (k) := a i * v k i + b i * v k (after i)
  let A := fun i : changes M => univ.filter fun k => u i.val k = 0
  let P := fun i : changes M => (A i).filter fun k => 0 < g i.val k
  have hg (i j : Fin n) : f j - f i = ∑ k, u j k * g i k := by
    rw [hab,he,he]
    unfold g
    simp only [mul_add,sum_add_distrib,mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ => by ring
  have he₀ (i : changes M) (k) (hk : k ∉ A i) : g i.val k = 0 := by
    have hi : u i.val k ≠ 0 := fun e => hk (mem_filter.mpr ⟨mem_univ _,e⟩)
    have hz (j) (hj : M i.val j = 0) : v k j = 0 := by
      rw [he] at hj
      exact (mul_eq_zero.mp ((sum_eq_zero_iff_of_nonneg (s := univ)
        (fun l _ => mul_nonneg (hu i.val l) (hv l j))).mp hj k (mem_univ _))).resolve_left hi
    simp only [g,hz _ (h.center _),hz _ (h.right _),mul_zero,add_zero]
  have le₁ (i j : changes M) (hs : P i ⊆ A j) : f j.val ≤ f i.val := by
    rw [← sub_nonpos,hg]
    apply sum_nonpos
    intro k _
    by_cases hi : k ∈ A i
    · rcases le_or_gt (g i.val k) 0 with hk|hk
      · exact mul_nonpos_of_nonneg_of_nonpos (hu j.val k) hk
      rw [(mem_filter.mp (hs (mem_filter.mpr ⟨hi,hk⟩))).2,zero_mul]
    rw [he₀ i k hi,mul_zero]
  have le₂ (i j : changes M) (hs : A i \ P i ⊆ A j) : f i.val ≤ f j.val := by
    rw [← sub_nonneg,hg]
    apply sum_nonneg
    intro k _
    by_cases hi : k ∈ A i
    · rcases le_or_gt (g i.val k) 0 with hk|hk
      · have hh : k ∉ P i := fun h' => hk.not_gt (mem_filter.mp h').2
        rw [(mem_filter.mp (hs (mem_sdiff.mpr ⟨hi,hh⟩))).2,zero_mul]
      exact mul_nonneg (hu j.val k) hk.le
    rw [he₀ i k hi,mul_zero]
  have hp (i) : P i ⊆ A i := filter_subset _ _
  have hi (i j : changes M) (h' : f i.val = f j.val) : i = j :=
    Subtype.ext (hf i.property j.property h')
  have hrev : Reversible A :=
    ⟨P,hp,fun i j u v => hi i j (le_antisymm (le₁ j i v) (le₁ i j u)),
      fun i j u v => hi i j (le_antisymm (le₂ i j u) (le₂ j i v))⟩
  have exact_sets (i j : changes M) (hs : A i ⊆ A j) : i = j :=
    hi i j (le_antisymm (le₂ i j (sdiff_subset.trans hs)) (le₁ i j ((hp i).trans hs)))
  have ha : IsAntichain (· ⊆ ·) (↑(univ.image A) : Set (Finset I)) := by
    intro x hx y hy hne hs
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact hne (congrArg A (exact_sets i j hs))
  have hinj : Function.Injective A := fun i j h => exact_sets i j (by rw [h])
  have ht := ha.sperner
  rw [card_image_of_injective _ hinj,card_univ,Fintype.card_coe] at ht
  refine le_min ht (Nat.le_floor ?_)
  simpa only [card_univ,Fintype.card_coe] using hrev.golden (B := univ) (fun _ => subset_univ _)

end RankCompetition.NR01.Transfer
