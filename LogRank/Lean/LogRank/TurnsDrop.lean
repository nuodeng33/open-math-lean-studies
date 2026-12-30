module

public import LogRank.TurnsCore
public import LogRank.LargeBlock
public import LogRank.Width

/-! A monochromatic rectangle on sturdy rows bounds the rank of
the entire column strip that it meets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Module LogRankConjecture
variable {X Y : Type} [Fintype X]

private theorem strip_bound {f : X → Y → Bool} {τ : ℝ}
    (hs : Mail.Sturdy (Submodule.span ℝ (Set.range (Mail.col f))) τ)
    (ht : 0 < τ) (A : Finset X) (ha : A.Nonempty) (T : Finset Y) (w : Bool)
    (hw : ∀ x ∈ A, ∀ y ∈ T, f x y = w) :
    τ * ((commMatrix (fun i (j : ↥T) => f i j)).rank : ℝ) ≤
      Real.log (Fintype.card X : ℝ) - Real.log (A.card : ℝ) + τ := by
  obtain ⟨x,hx⟩ := ha
  let g := fun i (j : ↥T) => f i j
  let V := Submodule.span ℝ (Set.range (Mail.col g))
  have hv : V ≤ Submodule.span ℝ (Set.range (Mail.col f)) :=
    Submodule.span_mono (by rintro _ ⟨j,rfl⟩; exact ⟨j.val,rfl⟩)
  have hc (i : X) (hi : i ∈ A) (v : EuclideanSpace ℝ X) (h : v ∈ V) : v i = v x := by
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
  let b := finBasis ℝ p.ker
  have hi := (b.linearIndependent.map' p.ker.subtype
    (LinearMap.ker_eq_bot.mpr p.ker.subtype_injective)).map' V.subtype
    (LinearMap.ker_eq_bot.mpr V.subtype_injective)
  have hh := hs A ⟨x,hx⟩ _ _ hi (fun j => hv (b j).val.property)
    (fun i h j => (hc i h _ (b j).val.property).trans (LinearMap.mem_ker.mp (b j).property))
  have hr : (commMatrix g).rank ≤ finrank ℝ p.ker + 1 := by
    rw [← Mail.col_finrank g]
    change finrank ℝ V ≤ _
    rw [← p.finrank_range_add_finrank_ker,add_comm]
    exact Nat.add_le_add_left (Submodule.finrank_le p.range |>.trans_eq (finrank_self ℝ)) _
  have hl := mul_le_mul_of_nonneg_left
    (show ((commMatrix g).rank : ℝ) ≤ (finrank ℝ p.ker : ℝ) + 1 by exact_mod_cast hr) ht.le
  rw [mul_add,mul_one] at hl
  exact hl.trans (add_le_add_left hh _)

theorem slice [Fintype Y] [Nonempty X] {f : X → Y → Bool} {τ : ℝ} {d : ℕ}
    (hs : Mail.Sturdy (Submodule.span ℝ (Set.range (Mail.col f))) τ)
    (ht : 0 < τ) (hd : detCommComplexity f ≤ d) (S : Finset Y) (hne : S.Nonempty) :
    ∃ T : Finset Y, T ⊆ S ∧ T.Nonempty ∧ S.card ≤ 2^(d+1)*T.card ∧
      τ * ((commMatrix (fun i (j : ↥T) => f i j)).rank : ℝ) ≤ d + 1 + τ := by
  have h := (computes_iff f).mpr hd
  obtain ⟨A,_,T,hT,hA,hB,w,hw⟩ := large_block_of_covers (by positivity : 0 < 2^d)
    (h.covers false) (h.covers true) univ S
  rw [card_univ,← Nat.mul_two,← pow_succ] at hA
  rw [← Nat.mul_two,← pow_succ] at hB
  have ha := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hA)
  have hn := Nat.pos_of_mul_pos_left ((card_pos.mpr hne).trans_le hB)
  refine ⟨T,hT,card_pos.mp hn,hB,(strip_bound hs ht A (card_pos.mp ha) T w hw).trans ?_⟩
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < Fintype.card X)
    (by exact_mod_cast hA : (Fintype.card X : ℝ) ≤ 2^(d+1) * A.card)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Nat.cast_add,Nat.cast_one] at hlog
  have htwo := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (by positivity : (0:ℝ) ≤ d + 1)
  linarith only [hlog,htwo]

end LogRank.Turns
