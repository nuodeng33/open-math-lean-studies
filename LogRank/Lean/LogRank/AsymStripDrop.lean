module

public import LogRank.AsymBase
public import LogRank.TurnsDrop

/-! Charge the rank of a column strip only to the row loss of its rectangle. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Asym

open Finset Module LogRankConjecture
open scoped Classical
variable {X Y : Type} [Fintype X] {b B r : ℕ} {f : X → Y → Bool} {τ : ℝ}

/-- A monochromatic rectangle loses at most one dimension on passing to
the space of all strip columns that vanish on its row set. -/
theorem strip_rank (hs : Mail.Sturdy (Submodule.span ℝ (Set.range (Mail.col f))) τ)
    (ht : 0 < τ) (A : Finset X) (ha : A.Nonempty) (T : Finset Y) (z : Bool)
    (hw : ∀ x ∈ A, ∀ y ∈ T, f x y = z) :
    τ * ((commMatrix (fun i (j : ↥T) => f i j)).rank : ℝ) ≤
      Real.log (Fintype.card X : ℝ) - Real.log (A.card : ℝ) + τ := by
  obtain ⟨x,hx⟩ := ha
  let g := fun i (j : ↥T) => f i j
  let V := Submodule.span ℝ (Set.range (Mail.col g))
  have hv : V ≤ Submodule.span ℝ (Set.range (Mail.col f)) :=
    Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨j.val,rfl⟩)
  have he (i : X) (hi : i ∈ A) (v : EuclideanSpace ℝ X) (h : v ∈ V) : v i = v x := by
    induction h using Submodule.span_induction with
    | mem v h =>
      obtain ⟨j,rfl⟩ := h
      simp only [Mail.col_apply,commMatrix,g,hw i hi _ j.property,hw x hx _ j.property]
    | zero => rfl
    | add v u _ _ ih jh => exact congrArg₂ (· + ·) ih jh
    | smul a v _ ih => exact congrArg (a * ·) ih
  let p : V →ₗ[ℝ] ℝ :=
    { toFun := fun v => v.val x
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let e := finBasis ℝ p.ker
  have hi := (e.linearIndependent.map' p.ker.subtype
    (LinearMap.ker_eq_bot.mpr p.ker.subtype_injective)).map' V.subtype
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  have hh := hs A ⟨x,hx⟩ _ _ hi (fun j => hv (e j).val.property)
    (fun i h j => (he i h _ (e j).val.property).trans (LinearMap.mem_ker.mp (e j).property))
  have hr : (commMatrix g).rank ≤ finrank ℝ p.ker + 1 := by
    rw [← Mail.col_finrank g]
    change finrank ℝ V ≤ _
    rw [← p.finrank_range_add_finrank_ker,add_comm]
    exact Nat.add_le_add_left (Submodule.finrank_le p.range |>.trans_eq (finrank_self ℝ)) _
  have hl := mul_le_mul_of_nonneg_left
    (show ((commMatrix g).rank : ℝ) ≤ (finrank ℝ p.ker : ℝ) + 1 by exact_mod_cast hr) ht.le
  rw [mul_add,mul_one] at hl
  exact hl.trans (add_le_add_left hh _)

/-- Every nonempty set of columns contains a large strip of controlled rank. -/
theorem slice [Fintype Y] [Nonempty X] (h : Blocks b B r)
    (hr : (commMatrix f).rank ≤ r)
    (hs : Mail.Sturdy (Submodule.span ℝ (Set.range (Mail.col f))) τ)
    (ht : 0 < τ) (S : Finset Y) (hne : S.Nonempty) :
    ∃ T : Finset Y, T ⊆ S ∧ T.Nonempty ∧ S.card ≤ 2^B*T.card ∧
      τ * ((commMatrix (fun i (j : ↥T) => f i j)).rank : ℝ) ≤ b + τ := by
  have : Nonempty ↥S := ⟨⟨hne.choose,hne.choose_spec⟩⟩
  have hg : (commMatrix (fun i (j : ↥S) => f i j)).rank ≤ r :=
    (Matrix.rank_submatrix_le (commMatrix f) id (fun j : ↥S => j.val)).trans hr
  obtain ⟨A,U,z,hA,hU,he⟩ := h _ hg
  let T := U.image Subtype.val
  have hT : T ⊆ S := image_subset_iff.mpr (fun j _ => j.property)
  have hcard : S.card ≤ 2^B*T.card := by
    rw [Fintype.card_coe] at hU
    rwa [show T.card = U.card from card_image_of_injective _ Subtype.val_injective]
  have ha := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hA)
  have hn := Nat.pos_of_mul_pos_left ((card_pos.mpr hne).trans_le hcard)
  have hw : ∀ x ∈ A, ∀ y ∈ T, f x y = z := by
    intro x hx y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact he x hx j hj
  refine ⟨T,hT,card_pos.mp hn,hcard,(strip_rank hs ht A (card_pos.mp ha) T z hw).trans ?_⟩
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < Fintype.card X)
    (by exact_mod_cast hA : (Fintype.card X : ℝ) ≤ 2^b * A.card)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlog
  have htwo := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (Nat.cast_nonneg b)
  linarith only [hlog,htwo]

end LogRank.Asym
