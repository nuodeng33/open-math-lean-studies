module

public import RankCompetition.TR05.FanOrder

/-!
A second derivative in two different factors detects one corner
with multiplicity two. It is the final column in the collision test.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

namespace Vertices
variable (C : Chart K Q) {e f : K} {q : Q}

theorem two_sides (s : Finset K) (x y : K → ℝ) (a b : K) (hne : a ≠ b) (hs : s = {a,b}) :
    Chart.dd s 0 x y = x a * y b + x b * y a := by
  subst s
  simp [Chart.dd,Chart.d,Chart.m,hne,hne.symm]

theorem square (he : e ≠ f) (hq : C.mask q = {e,f}) :
    C.quad 0 (delta e + delta f) = (2:ℝ) • delta q := by
  funext r
  have hd (i) (hi : i ≠ e) (hj : i ≠ f) : (delta e + delta f) i = 0 := by
    rw [Pi.add_apply,off_delta hi,off_delta hj,add_zero]
  by_cases h : r = q
  · subst r
    rw [Chart.quad,two_sides _ _ _ e f he hq,Pi.smul_apply,at_delta,
      Pi.add_apply,Pi.add_apply,at_delta,at_delta,off_delta he,off_delta he.symm]
    norm_num
  rw [Pi.smul_apply,off_delta h,smul_zero]
  by_cases h₁ : 2 < (C.mask r).card
  · exact dd_out C _ _ r h₁
  by_cases h₂ : (C.mask r).card = 2
  · obtain ⟨a,b,hab,ha⟩ := card_eq_two.mp h₂
    rw [Chart.quad,two_sides _ _ _ a b hab ha]
    by_cases h₃ : (delta e + delta f) a = 0
    · rw [h₃];ring
    have hb : (delta e + delta f) b = 0 := by
      by_contra h₄
      have h₅ : a = e ∨ a = f := by by_contra! hn; exact h₃ (hd a hn.1 hn.2)
      have h₆ : b = e ∨ b = f := by by_contra! hn; exact h₄ (hd b hn.1 hn.2)
      apply h
      apply C.inj
      rw [ha,hq]
      ext i
      simp only [mem_insert,mem_singleton]
      grind
    rw [hb];ring
  rw [Chart.quad,Chart.dd]
  refine sum_eq_zero fun i hi => ?_
  have ht : (C.mask r).erase i = ∅ :=
    card_eq_zero.mp (by rw [card_erase_of_mem hi];omega)
  simp [ht,Chart.d]

theorem corner (he : e ≠ f) (hq : C.mask q = {e,f}) :
    delta q = point C q - point C (C.site e) - point C (C.site f) + point C C.pivot := by
  funext r
  have h₀ : C.mask r ⊆ C.mask q ↔ (∀ i ∈ C.mask r, i = e ∨ i = f) := by
    simp [hq,subset_iff]
  have he₁ : C.mask r ⊆ C.mask (C.site e) ↔ ∀ i ∈ C.mask r, i = e := by
    simp [C.single,subset_iff]
  have he₂ : C.mask r ⊆ C.mask (C.site f) ↔ ∀ i ∈ C.mask r, i = f := by
    simp [C.single,subset_iff]
  have hp : C.mask r ⊆ C.mask C.pivot ↔ ∀ i, i ∉ C.mask r := by
    rw [C.empty]
    simp [subset_iff]
  simp only [delta,Pi.single_apply,Pi.add_apply,Pi.sub_apply,vo,h₀,he₁,he₂,hp]
  by_cases h : r = q
  · subst r
    simp [hq,he,he.symm]
    exact ⟨f,fun _ => rfl⟩
  have hx : C.mask r ≠ {e,f} := fun ha => h (C.inj (ha.trans hq.symm))
  rw [ite_eq_right h]
  split_ifs <;> first | norm_num; done | exfalso;apply hx;ext i;simp;grind
end Vertices

end RankCompetition.TR05.Fan
