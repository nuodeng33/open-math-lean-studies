module

public import RankCompetition.NR01.TransferOverlapRank

/-! Exposing a vertex over any prescribed feasible point. It is
enough that the objective vanish on all nonnegative directions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Module
open scoped Classical

namespace RankCompetition.NR01.Transfer.Fibers

open Odd.Slice

variable {I : Type*} [Fintype I] {W : Submodule ℝ (I → ℝ)}
  {b x : I → ℝ} {f : Module.Dual ℝ (I → ℝ)}

lemma select_direction (hf : ∀ z ∈ W, (∀ i, 0 ≤ z i) → f z = 0)
    {v : I → ℝ} (hv : v ∈ W) (hne : v ≠ 0)
    (hz : ∀ i ∈ active x, v i = 0) :
    ∃ u ∈ W, (∀ i ∈ active x, u i = 0) ∧ 0 ≤ f u ∧ ∃ i ∈ univ, u i < 0 := by
  by_cases hn : ∃ i ∈ univ, v i < 0
  · rcases le_or_gt 0 (f v) with h|h
    · exact ⟨v,hv,hz,h,hn⟩
    refine ⟨-v,W.neg_mem hv,fun i hi => by simp [hz i hi],by simpa using h.le,?_⟩
    by_contra! hu
    have he := hf _ (W.neg_mem hv) fun i => hu i (mem_univ i)
    rw [map_neg,neg_eq_zero] at he
    exact h.ne he
  push Not at hn
  refine ⟨-v,W.neg_mem hv,fun i hi => by simp [hz i hi],
    by rw [map_neg,hf _ hv (fun i => hn i (mem_univ i)),neg_zero],?_⟩
  by_contra! hu
  apply hne
  ext i
  exact le_antisymm (neg_nonneg.mp (hu i (mem_univ i))) (hn i (mem_univ i))

theorem maximize (hx : Feasible W b x)
    (hf : ∀ z ∈ W, (∀ i, 0 ≤ z i) → f z = 0) :
    ∃ v : Points W b, active x ⊆ active v.val ∧ f x ≤ f v.val := by
  let options := univ.filter fun A : Finset I =>
    ∃ y, Feasible W b y ∧ active x ⊆ active y ∧ f x ≤ f y ∧ A = active y
  have he : options.Nonempty := ⟨active x, mem_filter.mpr
    ⟨mem_univ _,x,hx,Subset.refl _,le_rfl,rfl⟩⟩
  obtain ⟨A,ha,hm⟩ := options.exists_max_image card he
  obtain ⟨y,hy,hxy,hfxy,rfl⟩ := (mem_filter.mp ha).2
  have hd : Determines W (active y) := by
    intro v hv hvz
    by_contra hvne
    obtain ⟨u,hu,huz,hfu,hun⟩ := select_direction hf hv hvne hvz
    obtain ⟨t,ht,hp,j,_,hj,_,hjz⟩ := step (fun i _ => hy.2 i)
      (fun i _ e => (huz i (mem_active.mpr e)).symm.le) hun
    have hw : Feasible W b (y + t • u) := by
      refine ⟨?_,fun i => hp i (mem_univ _)⟩
      rw [add_sub_right_comm]
      exact W.add_mem hy.1 (W.smul_mem _ hu)
    have hs : active y ⊂ active (y + t • u) := by
      have hs' : active y ⊆ active (y + t • u) := by
        intro i hi
        simp [mem_active.mp hi,huz i hi]
      exact (ssubset_iff_of_subset hs').mpr ⟨j,mem_active.mpr hjz,fun h => hj.ne' (mem_active.mp h)⟩
    have he' : f x ≤ f (y+t • u) := by
      rw [map_add,map_smul,smul_eq_mul]
      exact hfxy.trans (le_add_of_nonneg_right (mul_nonneg ht.le hfu))
    exact (card_lt_card hs).not_ge (hm _ (mem_filter.mpr
      ⟨mem_univ _,_,hw,hxy.trans hs.1,he',rfl⟩))
  exact ⟨⟨y,hy,hd⟩,hxy,hfxy⟩

end RankCompetition.NR01.Transfer.Fibers
