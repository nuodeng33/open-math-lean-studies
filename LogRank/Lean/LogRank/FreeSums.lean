module

public import LogRank.PairedCriterion

/-! Dissociated columns and signed sums, following Hambardzumyan,
Lovett and Shirley, arXiv:2510.02583, Section 2. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {M : Matrix X Y ℝ} {S T : Finset Y}

def total (M : Matrix X Y ℝ) (S : Finset Y) := ∑ i ∈ S, M.col i

def Free (M : Matrix X Y ℝ) (S : Finset Y) :=
  ∀ V ⊆ S, ∀ W ⊆ S, total M V = total M W → V = W

theorem zero_free (M : Matrix X Y ℝ) : Free M ∅ := by
  intro V hv W hw _
  simp_all

theorem maximal [Fintype Y] (M : Matrix X Y ℝ) :
    ∃ S, Free M S ∧ ∀ T, Free M T → T.card ≤ S.card := by
  classical
  let A := univ.filter (Free M)
  obtain ⟨S,hS,hm⟩ := exists_max_image A card ⟨∅,mem_filter.mpr ⟨mem_univ _,zero_free M⟩⟩
  exact ⟨S,(mem_filter.mp hS).2,fun _ h => hm _ (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem swap_member [DecidableEq Y] {y : Y} {A B : Finset Y} (ha : A ⊆ insert y S)
    (hb : B ⊆ insert y S) (hy : y ∈ B) (hn : y ∉ A)
    (he : total M A = total M B) :
    ∃ P ⊆ S, ∃ N ⊆ S, M.col y = total M P - total M N := by
  refine ⟨A,fun z hz => (mem_insert.mp (ha hz)).resolve_left (by
    rintro rfl; contradiction),B.erase y,?_,?_⟩
  · intro z hz
    obtain ⟨hu,hv⟩ := mem_erase.mp hz
    exact (mem_insert.mp (hb hv)).resolve_left hu
  rw [he,eq_sub_iff_add_eq,add_comm]
  exact sum_erase_add _ _ hy

theorem signed [DecidableEq Y] (h : Free M S)
    (hm : ∀ T, Free M T → T.card ≤ S.card) (y : Y) :
    ∃ P ⊆ S, ∃ N ⊆ S, M.col y = total M P - total M N := by
  by_cases hy : y ∈ S
  · exact ⟨{y},singleton_subset_iff.mpr hy,∅,empty_subset _,by simp [total]⟩
  have hn : ¬ Free M (insert y S) := by
    intro ht
    have := hm _ ht
    rw [card_insert_of_notMem hy] at this
    omega
  unfold Free at hn
  push Not at hn
  obtain ⟨A,ha,B,hb,he,hne⟩ := hn
  by_cases hu : y ∈ A <;> by_cases hv : y ∈ B
  · have hs (T : Finset Y) (ht : T ⊆ insert y S) : T.erase y ⊆ S := by
      intro z hz
      obtain ⟨h₁,h₂⟩ := mem_erase.mp hz
      exact (mem_insert.mp (ht h₂)).resolve_left h₁
    have hh : total M (A.erase y) = total M (B.erase y) := by
      apply add_right_cancel (b := M.col y)
      unfold total at *
      rw [sum_erase_add _ _ hu,sum_erase_add _ _ hv,he]
    have := congrArg (insert y) (h _ (hs _ ha) _ (hs _ hb) hh)
    rw [insert_erase hu,insert_erase hv] at this
    contradiction
  · exact swap_member hb ha hu hv he.symm
  · exact swap_member ha hb hv hu he
  have hs (T : Finset Y) (ht : T ⊆ insert y S) (h₀ : y ∉ T) : T ⊆ S :=
    fun _ hz => (mem_insert.mp (ht hz)).resolve_left (by rintro rfl;contradiction)
  exact False.elim (hne (h _ (hs _ ha hu) _ (hs _ hb hv) he))

end LogRank.Literals
