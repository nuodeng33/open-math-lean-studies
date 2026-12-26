module

public import TR03.Symmetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Merging entries of a positive spectrum cannot increase the ratio of
two consecutive elementary symmetric coefficients. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Finset
variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {a b : ι} {k : ℕ}

theorem rho_merge_pair {f g : ι → ℝ} (hf : Positive f) (hg : Positive g)
    (h : ∀ i ∈ s, g i = f i) (he : g b = f a + f b) (ha : a ∉ insert b s)
    (hb : b ∉ s) (hk : k ≤ (insert b s).card) :
    rho (insert b s) k g ≤ rho (insert a (insert b s)) k f := by
  rw [rho,rho,div_le_div_iff₀ (elem_pos hg hk)
    (elem_pos hf (by rw [card_insert_of_notMem ha]; omega))]
  have hh := elem_congr h
  have hp := hf a
  have hq := hf b
  have hs : ∀ i ∈ s, 0 ≤ f i := fun i _ => (hf i).le
  rcases k with _|_|k
  · simp only [elem_insert ha,elem_insert hb,he,hh,elem_zero]; exact le_of_eq (by ring)
  · simp only [elem_insert ha,elem_insert hb,he,hh,elem_zero]
    have hu := mul_nonneg (mul_nonneg hp.le hq.le)
      (add_nonneg (elem_nonneg hs 1) (add_nonneg hp.le hq.le))
    linarith only [hu]
  · simp only [elem_insert ha,elem_insert hb,he,hh]
    have hl := elem_log f s hs k (k+2) (by omega)
    have hl' := elem_log f s hs k (k+1) (by omega)
    have hu := mul_le_mul_of_nonneg_left
      (add_le_add hl (mul_le_mul_of_nonneg_left hl' (add_nonneg hp.le hq.le)))
      (mul_nonneg hp.le hq.le)
    linarith only [hu]

theorem rho_merge {f g : ι → ℝ} (hf : Positive f) (hg : Positive g)
    (h : ∀ i ∈ s, i ≠ b → g i = f i) (he : g b = f a + f b) (ha : a ∉ s)
    (hb : b ∈ s) (hk : k ≤ s.card) :
    rho s k g ≤ rho (insert a s) k f := by
  have hu := rho_merge_pair (s := s.erase b) hf hg
    (fun i hi => h i (mem_erase.mp hi).2 (mem_erase.mp hi).1) he
    (by rwa [insert_erase hb]) (notMem_erase _ _) (k := k) (by rwa [insert_erase hb])
  rwa [insert_erase hb] at hu

theorem rho_subset {u : Finset ι} {l : ι → ℝ} (hl : Positive l) (hs : s ⊆ u)
    (hk : k ≤ s.card) : rho s k l ≤ rho u k l := by
  have hu (t : Finset ι) : rho s k l ≤ rho (t ∪ s) k l := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [insert_union]
      by_cases he : i ∈ t ∪ s
      · rwa [insert_eq_of_mem he]
      exact ih.trans (rho_insert hl he k
        (hk.trans (card_le_card (subset_union_right (s₁ := t) (s₂ := s)))))
  simpa only [union_eq_left.mpr hs] using hu u

/-- The representative coordinates are s. Each extra coordinate i is merged
into the representative e i, with no restriction on the sizes of the fibers. -/
theorem rho_fold (s t : Finset ι) (dst : Disjoint s t) (e : ι → ι)
    (he : ∀ i ∈ t, e i ∈ s) (hk : k ≤ s.card) (f g : ι → ℝ)
    (hf : Positive f)
    (h : ∀ i ∈ s, g i = f i + ∑ j ∈ t, if e j = i then f j else 0) :
    rho s k g ≤ rho (t ∪ s) k f := by
  induction t using Finset.induction_on generalizing f with
  | empty =>
    rw [empty_union]
    exact (rho_congr (g := f) (by simpa using h) k).le
  | @insert a t ha ih =>
    have hb := he a (mem_insert_self _ _)
    have hh : a ∉ s := fun h' => disjoint_left.mp dst h' (mem_insert_self _ _)
    let u (i : ι) := f i + if e a = i then f a else 0
    have hu : Positive u := by
      intro i
      dsimp [u]
      split
      · exact add_pos (hf i) (hf a)
      · exact add_pos_of_pos_of_nonneg (hf i) le_rfl
    have hd : Disjoint s t :=
      disjoint_left.mpr fun i hi hj => disjoint_left.mp dst hi (mem_insert_of_mem hj)
    have h' (i : ι) (hi : i ∈ s) :
        g i = u i + ∑ j ∈ t, if e j = i then u j else 0 := by
      have hx : ∑ j ∈ t, (if e j = i then u j else 0) =
          ∑ j ∈ t, (if e j = i then f j else 0) := by
        refine sum_congr rfl fun j hj => ?_
        have hn : e a ≠ j := fun hj' => disjoint_left.mp hd (hj' ▸ hb) hj
        simp only [u,ite_eq_right hn,add_zero]
      rw [h i hi,sum_insert ha,hx,← add_assoc]
    rw [insert_union]
    refine (ih hd (fun i hi => he i (mem_insert_of_mem hi)) u hu h').trans ?_
    apply rho_merge hf hu (b := e a) _ _ _ (mem_union_right _ hb)
      (hk.trans (card_le_card subset_union_right))
    · intro i _ hne
      simp [u,Ne.symm hne]
    · simp [u,add_comm]
    · simp [ha,hh]

end TR03
