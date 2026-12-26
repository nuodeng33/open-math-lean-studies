module

public import RankCompetition.NR01.TransferChanges

/-! A split whose row differences have zero constant term gives
a counting bound on the original slack matrix. The individual rows
of either summand need not belong to the row span of the polygon. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open Odd.Gon Feedback

variable {n r : ℕ} {M N : Fin n → Fin n → ℝ}

lemma slack_right (i : Fin n) : slack n i (after i) = 0 := by
  rw [scalar,(after_angle i).1,(after_angle i).2,← cos_sub,axis,
    show ray i+theta n-(ray i+2*theta n) = -theta n by ring,cos_neg,sub_self]

lemma slack_strict (hn : 3 ≤ n) (i : Fin n) : 0 < slack n (before i) (after i) := by
  have hh : slack n (before i) (after i) - slack n i (after i) =
      2*sin (ray (after i)-ray i)*sin (theta n) := by
    rw [(incident_angles i (after i)).1,(incident_angles i (after i)).2,cos_add,
      cos_sub (ray (after i)-ray i) (theta n)]
    ring
  rw [slack_right,sub_zero,sin_after,sub_self,zero_add] at hh
  rw [hh]
  exact mul_pos (mul_pos (by norm_num) (sin_step hn)) (Odd.Gon.sin_pos hn)

lemma linear_part_of_split (h : HarmonicRows M) (hm : ∀ i j, 0 ≤ M i j)
    (hn : ∀ i j, 0 ≤ N i j) (he : ∀ i j, M i j + N i j = slack n i j) :
    LinearPart M := by
  have hz (i j) (h : slack n i j = 0) : M i j = 0 :=
    ((add_eq_zero_iff_of_nonneg (hm i j) (hn i j)).mp ((he i j).trans h)).1
  exact ⟨hm,fun i => hz i i (by simp [(incident_angles i i).2]),
    fun i => hz _ _ (slack_right i),fun i => hz _ _ (by simp [(incident_angles i i).1]),h⟩

lemma harmonic_complement (h : HarmonicRows M) (he : ∀ i j, M i j + N i j = slack n i j) :
    HarmonicRows N := by
  intro i j
  obtain ⟨a,b,hh⟩ := h i j
  refine ⟨cos (axis j)-cos (axis i)-a,sin (axis j)-sin (axis i)-b,?_⟩
  intro k
  have h₁ := he i k
  have h₂ := he j k
  rw [scalar] at h₁ h₂
  linarith only [h₁,h₂,hh k]

theorem LinearPart.total_changes (hn : 3 ≤ n)
    (h : ∀ i j, M i j + N i j = slack n i j) :
    n ≤ (changes M).card + (changes N).card := by
  have hc : univ ⊆ changes M ∪ changes N := by
    intro i _
    have he := slack_strict hn i
    rw [← h] at he
    rcases lt_or_ge 0 (M (before i) (after i)) with hi|hi
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,by linarith⟩)
  simpa using (card_le_card hc).trans (card_union_le _ _)

def part (u : Fin n → Fin r → ℝ) (v : Fin r → Fin n → ℝ)
    (B : Finset (Fin r)) (i j : Fin n) := ∑ k ∈ B, u i k * v k j

lemma LinearPart.limit {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
    {B : Finset (Fin r)} (h : LinearPart (part u v B)) (hn : 3 ≤ n)
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j) :
    (changes (part u v B)).card ≤ places B.card := by
  rw [← Fintype.card_coe B]
  apply h.count hn (u := fun i k => u i k.val) (v := fun k j => v k.val j)
    (fun _ _ => hu _ _) (fun _ _ => hv _ _)
  intro i j
  exact sum_subtype B (fun _ => Iff.rfl) (fun k => u i k * v k j)

theorem split_width (hn : 3 ≤ n) {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {B : Finset (Fin r)} (h : HarmonicRows (part u v B)) :
    n ≤ places B.card + places Bᶜ.card := by
  have hp (T) (i j) : 0 ≤ part u v T i j :=
    sum_nonneg (fun _ _ => mul_nonneg (hu _ _) (hv _ _))
  have ht (i j) : part u v B i j + part u v Bᶜ i j = slack n i j :=
    (sum_add_sum_compl B (fun k => u i k * v k j)).trans (he i j).symm
  have h₁ := linear_part_of_split h (hp B) (hp Bᶜ) ht
  have h₂ := linear_part_of_split (harmonic_complement h ht) (hp Bᶜ) (hp B)
    (fun i j => (add_comm _ _).trans (ht i j))
  exact (LinearPart.total_changes hn ht).trans
    (Nat.add_le_add (h₁.limit hn hu hv) (h₂.limit hn hu hv))

theorem lower_split (hn : 3 ≤ n) {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j)
    {B : Finset (Fin r)} (hb : 7*B.card ≤ 5*r) (hc : 7*Bᶜ.card ≤ 5*r)
    (h : HarmonicRows (part u v B)) : prediction n ≤ r := by
  have hr := three_from_places (r := r) hn (by
    have ht := letters_sperner hn hu hv he (B := univ) (W := univ)
      (fun _ _ k hk => (hk (mem_univ _)).elim)
    simpa using ht)
  have ht : B.card+Bᶜ.card = r := by
    rw [card_compl,Fintype.card_fin]
    have hh := card_le_univ B
    rw [Fintype.card_fin] at hh
    omega
  have hg := two_bound B.card Bᶜ.card (by omega) (by omega) (by omega)
  rw [ht] at hg
  exact prediction_of_capacity hn ((Nat.mul_le_mul_left 8
    (Nat.pow_le_pow_left (split_width hn hu hv he h) 2)).trans hg)

end RankCompetition.NR01.Transfer
