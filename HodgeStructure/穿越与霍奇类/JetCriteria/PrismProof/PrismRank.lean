import PrismStable
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

noncomputable section
namespace Prism
open Module
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [LinearOrder I]
variable (g : I → V ≃ₗ[K] V)

def rowMap (i : I) : V →ₗ[K] (I → V) where
  toFun := row g i
  map_add' x y := by
    funext j
    simp only [row,map_add,Pi.add_apply]
    split
    · abel
    · split <;> abel
  map_smul' a x := by
    funext j
    simp only [row,map_smul,Pi.smul_apply,RingHom.id_apply]
    split
    · rw [smul_neg,smul_add]
    · split <;> simp only [smul_neg,smul_sub]

omit [LinearOrder I] in
theorem no_line (h : simpleIn g) (hd : finrank K V ≠ 1)
    {x : V} (hx : ∀ j, g j x = x ∨ g j x = -x) : x = 0 := by
  by_contra he
  have ht : Submodule.span K {x} = ⊤ := by
    apply h
    · exact fun h0 => he (Submodule.span_singleton_eq_bot.mp h0)
    · intro j y hy
      obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [map_smul]
      apply Submodule.mem_span_singleton.mpr
      rcases hx j with h1 | h2
      · exact ⟨a,by rw [← h1, LinearEquiv.symm_apply_apply, h1]⟩
      · have en : (g j).symm x = -x := by
          apply (g j).injective
          rw [LinearEquiv.apply_symm_apply, map_neg, h2, neg_neg]
        exact ⟨-a,by rw [en,neg_smul,smul_neg]⟩
  apply hd
  have hz := finrank_span_singleton (K := K) he
  rw [ht,finrank_top] at hz
  exact hz

theorem row_inj (h : simpleIn g) (hd : finrank K V ≠ 1) (i : I) :
    Function.Injective (rowMap g i) := by
  intro x y e
  have hz : rowMap g i (x-y) = 0 := by rw [map_sub,e,sub_self]
  apply sub_eq_zero.mp
  apply no_line g h hd
  intro j
  have hj : row g i (x-y) j = 0 := congrFun hz j
  unfold row at hj
  split at hj
  · exact Or.inr (eq_neg_iff_add_eq_zero.mpr (neg_eq_zero.mp hj))
  · left
    apply sub_eq_zero.mp
    split at hj
    · exact neg_eq_zero.mp hj
    · exact hj

def displacement (i : I) : chord g →ₗ[K] (I → V) :=
  (rowMap g i).comp ((hit g i).comp (chord g).subtype)

theorem displacement_eq (i : I) (v : chord g) :
    displacement g i v = move g i v.val - v.val := by
  simp [displacement,move]
  rfl

theorem jump_range (h : simpleIn g) (hd : finrank K V ≠ 1) (i : I) :
    (displacement g i).range =
      ((rowMap g i).comp (level g i).subtype).range := by
  apply le_antisymm
  · rintro _ ⟨v,rfl⟩
    exact ⟨⟨hit g i v.1,same_level g (chord_levels g v.2 i)⟩, rfl⟩
  · rintro _ ⟨⟨x,hx⟩,rfl⟩
    by_cases e : x = 0
    · exact ⟨0,by simp [e]⟩
    have ne : chord g ≠ ⊥ := by
      intro hb
      have hz := in_chord g i hx
      rw [hb,Submodule.mem_bot] at hz
      exact e (row_inj g h hd i (hz.trans (map_zero _).symm))
    have hs := (irreducible g h).1
    obtain ⟨a,ha⟩ := LinearMap.mem_range.mp hx
    have hg : g i a ∈ seen g (chord g) := by
      rw [everything g h hs ne]
      exact Submodule.mem_top
    obtain ⟨v,hv,he⟩ := Submodule.mem_map.mp (carry g hs i hg)
    change g i a - a = x at ha
    rw [LinearEquiv.symm_apply_apply,ha] at he
    exact ⟨⟨v,hv⟩,congrArg (rowMap g i) he⟩

theorem jump_rank (h : simpleIn g) (hd : finrank K V ≠ 1) (i : I) :
    finrank K (displacement g i).range = finrank K (level g i) := by
  rw [jump_range g h hd]
  exact LinearMap.finrank_range_of_inj
    ((row_inj g h hd i).comp (Submodule.subtype_injective _))

end Prism
