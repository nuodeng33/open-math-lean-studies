module

public import LogRank.TileResidue

/-! A large dimension can be halved with logarithmic loss proportional to the squared radius. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable {S : Finset X} {R : ℝ}

theorem tiny (h : Weak (grid x S)) (hs : S.Nonempty) (hx : ∀ i ∈ S, ‖x i‖ ≤ R)
    (hf : Set.InjOn x (S : Set X)) (hr : 2*R < 1) : S.card = 1 := by
  apply le_antisymm _ (card_pos.mpr hs)
  apply card_le_one.mpr
  intro i hi j hj
  apply hf hi hj
  by_contra he
  have he₀ := (h.one_le_norm (in_grid hi hj) (sub_ne_zero.mpr he)).trans
    (norm_sub_le _ _)
  linarith only [he₀,hx i hi,hx j hj,hr]

variable [FiniteDimensional ℝ E]

theorem large_step (h : Weak (grid x S)) (hs : S.Nonempty)
    (hR : 0 < R) (hx : ∀ i ∈ S, ‖x i‖ ≤ R)
    (h₀ : (2:ℝ)^37*R^2 < dim (grid x S)) :
    ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧ log S.card - log T.card ≤ 2^39*R^2 ∧
        2*(dim (grid x T) : ℝ) ≤ dim (grid x S) := by
  let d := dim (grid x S)
  have hd : 0 < (d:ℝ) := lt_trans (by positivity) h₀
  let β := 2^37*R^2/(d:ℝ)
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨T,ht,hne,he,hf⟩ := capture h hs hR hx hb ((div_le_one hd).mpr h₀.le)
  have heq : β*d = 2^37*R^2 := div_mul_cancel₀ _ hd.ne'
  refine ⟨T,ht,hne,?_,?_⟩
  · change log S.card - log T.card ≤ 4*β*d at he
    linarith only [he,heq]
  · apply le_of_mul_le_mul_left _ hb
    change _ ≤ β*d
    linarith only [heq,hf]

end LogRank.Tile
