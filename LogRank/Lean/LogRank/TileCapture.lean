module

public import LogRank.TileTest
public import LogRank.TileBasis
public import LogRank.Dyad

/-! Affine concentration from the entropy of sums on the successive parity quotients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable [FiniteDimensional ℝ E] {S : Finset X} {R β : ℝ}

theorem Best.affine (h : Weak (grid x S)) (hs : S.Nonempty)
    (hR : 0 < R) (hx : ∀ i ∈ S, ‖x i‖ ≤ R)
    (hb : 0 < β) (hu : β ≤ 1) (ht : Best x β S) :
    β * (dim (grid x S) : ℝ) ≤ (2:ℝ)^36 * R^2 := by
  obtain ⟨b,hi⟩ := basis h
  obtain ⟨G,_,_,φ,hG,hd⟩ := parity b
  let L := grid x S
  let o : ↥S := ⟨hs.choose,hs.choose_spec⟩
  have hy (i : ↥S) : ‖(shift x S o i:E)‖ ≤ 2 * R := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hx _ i.property) (hx _ o.property))
  have hc : (dim L:ℝ) ≤ 2^18 * (2*R)^2 * (2^16/β) := by
    apply pack_le h b hi (by positivity) (by positivity) (copies_total hb hu)
    intro m
    apply digits_strong φ hG (rowLaw o) (shift x S o) hy _ (yieldAt L) m
    intro j _ u
    have htj := ht.test h hb φ hd hG o j
    have he := Dyad.sum_atom hG (Spread.law (rowLaw o) (fun i => φ (shift x S o i)))
      (copies β j) (scale j) _ (scale_floor j) htj u
    rw [neg_div, mul_div_cancel_right₀ _ (by linarith only [scale_floor j] :
      scale j + 8192 ≠ 0)] at he
    exact he
  exact (mul_le_mul_of_nonneg_left hc hb.le).trans_eq (by field_simp)

theorem capture : Capture := by
  intro E X _ _ _ x S R β h hs hr hx hb hu
  obtain ⟨T,ht,hne,hopt,he⟩ := pick h hb hs
  have h' : Weak (grid x T) := h.down (grid_mono x ht)
  refine ⟨T,ht,hne,he.trans ?_, hopt.affine h' hne hr (fun i hi => hx i (ht hi)) hb hu⟩
  exact mul_le_of_le_one_right (by positivity) (by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

end LogRank.Tile
