module

public import LogRank.LayersBasisDegree
public import LogRank.LayersCounts
import LogRank.RowCodes

/-! A single lower family realizes the ranks of every homogeneous
product space of a real sign table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Matrix Module

variable {X Y : Type} [Fintype Y] [Nonempty Y] {f : X → Y → Bool} {s : ℕ}

private theorem column_list (M : Matrix X Y ℝ) (hr : M.rank ≤ s) :
    ∃ c : Fin s → Y, Submodule.span ℝ (Set.range (M.col ∘ c)) =
      Submodule.span ℝ (Set.range M.col) := by
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨b,_,hb⟩ := code_columns M
  let c : Fin s → Y := fun i => if h : i.val < M.rank then b ⟨i.val,h⟩ else y
  refine ⟨c,le_antisymm (Submodule.span_mono (Set.range_comp_subset_range _ _)) ?_⟩
  rw [← hb]
  apply Submodule.span_mono
  rintro _ ⟨i,rfl⟩
  refine ⟨⟨i.val,i.isLt.trans_le hr⟩,?_⟩
  simp only [Function.comp_apply,c,dite_eq_left i.isLt]

theorem staircase (hs : 1 ≤ s) (hr : (Paths.signed f).rank ≤ s) :
    ∃ A : Finset (Finset (Fin (s-1))),
      (∀ ⦃S T : Finset (Fin (s-1))⦄, S ∈ A → T ⊆ S → T ∈ A) ∧
      ∀ d : ℕ, finrank ℝ (Halo.degree f d) = (A.filter fun S => S.card ≤ d).card := by
  obtain ⟨c,hc⟩ := column_list (Paths.signed f)
    (show (Paths.signed f).rank ≤ s-1+1 by omega)
  let v := (Paths.signed f).col ∘ c
  have hv : ∀ i, v i * v i = 1 := sign_list f c
  refine ⟨chosen (mon (twist v)),fun _ _ h ht => mon_lower (twist_sign hv) h ht,?_⟩
  intro d
  rw [degree_eq hc,generated_dim,layer_chosen (sign_list f c)]

theorem degree_ratio (hs : 1 ≤ s) (hr : (Paths.signed f).rank ≤ s) (d : ℕ) :
    finrank ℝ (Halo.degree f (d+1)) * volume (s-1) d ≤
      finrank ℝ (Halo.degree f d) * volume (s-1) (d+1) := by
  obtain ⟨A,hA,hd⟩ := staircase hs hr
  rw [hd,hd]
  exact mass_step hA le_rfl d

end LogRank.Layers
