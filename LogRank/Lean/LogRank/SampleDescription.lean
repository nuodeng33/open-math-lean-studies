module

public import LogRank.SampleMask
import Mathlib.Data.Fintype.Option

/-! Record the training pivots, the tested positions and the support
of the edits. No corrected values enter these finite descriptions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Sample
open Finset Matrix
variable {r n q L : ℕ}

theorem mask_count (A : Type) [Fintype A] (L : ℕ) :
    Fintype.card {E : Finset A // E.card ≤ L} ≤ (Fintype.card A+1)^L := by
  classical
  let F := {E : Finset A // E.card ≤ L}
  have h (S : F) : ∃ f : Fin L → Option A, ∀ i, i ∈ S.val ↔ ∃ k, f k = some i := by
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card ↥S.val ≤
      Fintype.card (Fin L) by rw [Fintype.card_coe,Fintype.card_fin]; exact S.property)
    let b (i : ↥S.val) := some i.val
    let d (_ : Fin L) : Option A := none
    refine ⟨Function.extend g b d,fun i => ⟨?_,?_⟩⟩
    · intro hi
      exact ⟨g ⟨i,hi⟩,g.injective.extend_apply b d _⟩
    rintro ⟨k,hk⟩
    by_cases hg : ∃ x, g x = k
    · obtain ⟨x,rfl⟩ := hg
      rw [g.injective.extend_apply] at hk
      rw [← Option.some.inj hk]
      exact x.property
    rw [Function.extend_apply' _ _ _ hg] at hk
    contradiction
  choose f hf using h
  have hi : Function.Injective f := by
    intro a b hab
    refine Subtype.ext (Finset.ext fun i => ?_)
    rw [hf a,hf b,hab]
  have ht := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_fin] at ht
  exact ht

abbrev Description (r n L : ℕ) :=
  (Fin n ↪ Fin r) × Finset (Fin r) × {E : Finset (Fin r × Fin r) // E.card ≤ L}

def fee (r n L : ℕ) : ℕ := r^n * (2^r * (r*r+1)^L)

theorem description_card (r n L : ℕ) :
    Fintype.card (Description r n L) ≤ fee r n L := by
  rw [Fintype.card_prod,Fintype.card_prod]
  refine Nat.mul_le_mul (card_emb_le n r) (Nat.mul_le_mul ?_ ?_)
  · rw [Fintype.card_finset,Fintype.card_fin]
  simpa only [Fintype.card_prod,Fintype.card_fin] using mask_count (Fin r × Fin r) L

def mask (E : Finset (Fin r × Fin r)) (j : Fin r) :=
  univ.filter fun i => (i,j) ∈ E

theorem mask_sum (E : Finset (Fin r × Fin r)) : ∑ j, (mask E j).card = E.card := by
  unfold mask
  simp only [card_filter]
  rw [sum_comm,← Fintype.sum_prod_type (fun z : Fin r × Fin r => if z ∈ E then (1:ℕ) else 0),
    sum_boole]
  simp

/-- A square on a particular ordered list of host positions. -/
def Flexible (M : Matrix (Fin r) (Fin r) ℝ) (q L : ℕ) : Prop :=
  ∃ A : Matrix (Fin r) (Fin r) ℝ, A.rank ≤ q ∧ nnz (M-A) ≤ L

def Described (M : Matrix (Fin r) (Fin r) ℝ) (q : ℕ) (z : Description r n L) : Prop :=
  z.2.1.card ≤ q ∧ (∀ j ∈ z.2.1, j ∉ Set.range z.1) ∧
    (∀ i, (mask z.2.2.val (z.1 i)).card ≤ n) ∧
    ∃ A : Matrix (Fin r) (Fin r) ℝ,
      Submodule.span ℝ (Set.range (A.col ∘ (Subtype.val : ↥z.2.1 → Fin r))) =
        Submodule.span ℝ (Set.range A.col) ∧
      ∀ i j, (i,j) ∉ z.2.2.val → A i j = M i j

theorem describe {M : Matrix (Fin r) (Fin r) ℝ}
    (h : Flexible M q L) (hn : q + L/(n+1) + n ≤ r) :
    ∃ z : Description r n L, Described M q z := by
  classical
  obtain ⟨A,ha,he⟩ := h
  let E := univ.filter fun z : Fin r × Fin r => (M-A) z.1 z.2 ≠ 0
  have hE : E.card ≤ L := he
  obtain ⟨c,_,hc⟩ := code_columns A
  let P := univ.map c
  have hp : P.card ≤ q := by
    unfold P
    rwa [card_map,card_univ,Fintype.card_fin]
  let B := univ.filter fun j => n < (mask E j).card
  have hb : B.card ≤ L/(n+1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
    apply le_trans _ hE
    rw [← mask_sum]
    calc
      _ ≤ ∑ j ∈ B, (mask E j).card := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun j hj => (mem_filter.mp hj).2
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  obtain ⟨e,hh⟩ := positions (n := n) (P ∪ B)
    (by have := card_union_le P B; omega)
  refine ⟨(e,P,⟨E,hE⟩),hp,?_,?_,A,?_,?_⟩
  · rintro _ hj ⟨i,rfl⟩
    exact hh i (mem_union_left _ hj)
  · intro i
    exact le_of_not_gt fun hn => hh i (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hn⟩))
  · apply le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _))
    rw [← hc]
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨c i,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩,rfl⟩
  intro i j hij
  apply Eq.symm
  apply sub_eq_zero.mp
  exact not_not.mp (fun hne => hij (mem_filter.mpr ⟨mem_univ _,hne⟩))

end LogRank.Sample
