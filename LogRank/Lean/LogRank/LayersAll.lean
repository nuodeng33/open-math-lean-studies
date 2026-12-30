module

public import LogRank.LayersGlue
public import LogRank.LayersExact

/-! Cover every row, reusing both dimension budgets and charging each lost dimension only once. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

variable [Fintype Y] [Nonempty Y]

theorem peel (d : ℕ) (n : ℕ) {X : Type} [Fintype X] (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ r) (hn : Fintype.card X ≤ n) :
    complete f d (rate r d) := by
  induction n generalizing X with
  | zero =>
    have : IsEmpty X := Fintype.card_eq_zero_iff.mp (by omega)
    exact empty _ _ _
  | succ n ih =>
    cases isEmpty_or_nonempty X with
    | inl hem => exact empty _ _ _
    | inr hx =>
      obtain ⟨E,O,hj,hc,hu,he,i,hi⟩ := at_rate f hr (le_refl (rate r d))
      apply stitch hj hc hu he
      let P : X → Prop := fun j => O j j ≤ 0
      have hp : Fintype.card (Subtype P) < Fintype.card X :=
        Fintype.card_lt_of_injective_of_notMem
          (f := (Subtype.val : Subtype P → X)) Subtype.val_injective
          (show i ∉ Set.range (Subtype.val : Subtype P → X) by
            rintro ⟨⟨x,hx⟩,rfl⟩
            exact hi.not_ge hx)
      exact ih (fun x : Subtype P => f x.val)
        ((rank_submatrix_le (commMatrix f) (Subtype.val : Subtype P → X) id).trans hr)
        (by omega)

theorem full_read [Fintype X] (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r) (d : ℕ) :
    ∃ (n m : ℕ) (z : X → Fin n → ℝ) (u : X → Fin m → ℝ)
      (L : Y → Matrix (Fin m) (Fin n) ℝ),
      n ≤ finrank ℝ (degree f (d+1)) ∧ m ≤ finrank ℝ (degree f d) ∧
      n ≤ volume r (d+1) ∧ m ≤ volume r d ∧ Reads f z u L (rate r d) := by
  obtain ⟨E,O,hj,he,ho,hl,hp⟩ := peel d _ f hr le_rfl
  obtain ⟨V,W,T,hv,hw,hc,ht⟩ := hj.raw
  have hV (i : X) : V i ⬝ᵥ V i ≤ rate r d * O i i := by
    rw [← gram_entry,hv]
    exact hl i
  have hW (i : X) : W i ⬝ᵥ W i = O i i := by rw [← gram_entry,hw]
  exact ⟨_,_,_,_,_,he,ho,he.trans (degree_le_volume f hr _),
    ho.trans (degree_le_volume f hr _),adjust V W T (fun i => O i i) (rate_pos r d)
      hV hW hp hc ht⟩

end LogRank.Layers
