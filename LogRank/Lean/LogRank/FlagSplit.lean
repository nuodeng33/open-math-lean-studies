module

public import LogRank.OppositeLoss

/-!
A second, disjoint cut can be made after an arbitrary initial
subspace has already been removed. The quadratic cost of the
initial subspace will only be charged once.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Paired

open ProductGrowth Matrix Module
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {P U T : Space X}

omit [Fintype Y] in
theorem two_pieces (D : X → Y → ℝ) (hD : ∀ y, (fun x => D x y) ∈ P ⊔ U) :
    ∃ (a : Fin (finrank ℝ P) → Y → ℝ) (b : Fin (finrank ℝ U) → Y → ℝ),
       ∀ x y, D x y = blend (coords P) a x y + blend (coords U) b x y := by
  have hel (y : Y) : ∃ u : P, ∃ v : U, u.val + v.val = fun x => D x y := by
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp (hD y)
    exact ⟨⟨u,hu⟩,⟨v,hv⟩,he⟩
  choose u v he using hel
  refine ⟨fun i y => (finBasis ℝ P).repr (u y) i,
    fun j y => (finBasis ℝ U).repr (v y) j,fun x y => ?_⟩
  exact (congrFun (he y) x).symm.trans (congrArg₂ (· + ·)
    (expand_coord _ _ _).symm (expand_coord _ _ _).symm)

theorem cut_family {I : Type} [Fintype I] (hP : P ≤ columns f)
    (u : I → X → ℝ) (a : Fin (finrank ℝ P) → Y → ℝ) (b : I → Y → ℝ)
    (he : ∀ x y, bitMatrix f x y = blend (coords P) a x y + blend u b x y)
    (hd : dim P + Fintype.card I = (bitMatrix f).rank) :
    cut f P = family b := by
  apply Submodule.eq_of_le_of_finrank_le (cut_contained a b u he)
  change dim (family b) ≤ dim (cut f P)
  have ht := (budget_cut f hP).1
  exact (finrank_range_le_card b).trans (by omega)

theorem flag_pieces (h : P ⊔ U ⊔ T = columns f)
    (hd : dim P + dim U + dim T = (bitMatrix f).rank)
    (ht : dim (P ⊔ U) + dim T = (bitMatrix f).rank) :
    ∃ (a : Fin (finrank ℝ P) → Y → ℝ) (b : Fin (finrank ℝ U) → Y → ℝ)
      (c : Fin (finrank ℝ T) → Y → ℝ),
    cut f P = family b ⊔ family c ∧ cut f (P ⊔ U) = family c ∧
      ∀ x y, bitMatrix f x y =
        blend (coords P) a x y + (blend (coords U) b x y + blend (coords T) c x y) := by
  obtain ⟨d,c,he⟩ := split h
  have hm : ∀ y, (fun x => blend (coords (P ⊔ U)) d x y) ∈ P ⊔ U := by
    intro y
    exact (coords_span _).le (blend_mem _ _ y)
  obtain ⟨a,b,hb⟩ := two_pieces _ hm
  have he' (x y) : bitMatrix f x y =
      blend (coords P) a x y + (blend (coords U) b x y + blend (coords T) c x y) := by
    rw [he,hb,add_assoc]
  have hp : P ⊔ U ≤ columns f := le_sup_left.trans h.le
  refine ⟨a,b,c,?_,cut_family hp _ _ _ he (by rw [Fintype.card_fin]; exact ht),he'⟩
  rw [← family_join]
  apply cut_family (le_sup_left.trans hp) (Sum.elim (coords U) (coords T)) a
  · intro x y
    rw [he']
    simp only [blend,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,← Nat.add_assoc]
  exact hd

end LogRank.Paired
