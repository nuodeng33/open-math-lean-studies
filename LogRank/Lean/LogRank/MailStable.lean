module

public import LogRank.MailStableRank

/-! Select rows by maximizing log cardinality minus a fixed cost per
remaining rank. Every subsequent rank drop pays the same price. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Mail
open LogRankConjecture Finset

theorem select {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {r : ℕ} (hr : (commMatrix f).rank ≤ r) {τ : ℝ} (ht : 0 < τ)
    {S : Finset X} (hs : S.Nonempty) :
    ∃ T : Finset X, T ⊆ S ∧ T.Nonempty ∧
      Real.log (S.card : ℝ) - Real.log (T.card : ℝ) ≤ τ*r ∧
      let V := Submodule.span ℝ (Set.range (col (fun (i : ↥T) y => f i y)))
      Module.finrank ℝ V ≤ r ∧ Sturdy V τ := by
  classical
  let d (A : Finset X) := (commMatrix (fun (i : ↥A) y => f i y)).rank
  have hd (A : Finset X) : d A ≤ r :=
    (Matrix.rank_submatrix_le (commMatrix f) (fun i : ↥A => i.val) id).trans hr
  let score (A : Finset X) := Real.log (A.card : ℝ) - τ * d A
  let family := S.powerset.filter Finset.Nonempty
  have hS : S ∈ family := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hs⟩
  obtain ⟨T,hT,hmax⟩ := exists_max_image family score ⟨S,hS⟩
  obtain ⟨h₀,hn⟩ := mem_filter.mp hT
  have hsub := mem_powerset.mp h₀
  have hl : Real.log (S.card : ℝ) - Real.log (T.card : ℝ) ≤ τ*r := by
    have h := hmax S hS
    unfold score at h
    have h₁ := mul_le_mul_of_nonneg_left
      (show (d S : ℝ) ≤ r by exact_mod_cast hd S) ht.le
    have h₂ : 0 ≤ τ * d T := by positivity
    linarith
  refine ⟨T,hsub,hn,hl,(col_finrank _).trans_le (hd T),?_⟩
  intro A ha t b hi hb hz
  let B := A.image Subtype.val
  have hc : B.card = A.card := card_image_of_injective _ Subtype.val_injective
  have hB : B ∈ family := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (image_subset_iff.mpr ?_),ha.image _⟩
    exact fun i _ => hsub i.property
  have hh : ∀ i : ↥B, ∃ u ∈ A, (u : X) = i.val :=
    fun i => mem_image.mp i.property
  choose l hm he using hh
  have hlower : d B + t ≤ d T := by
    have heq : (fun (i : ↥B) y => f (l i) y) = (fun (i : ↥B) y => f i y) := by
      funext i y
      rw [he]
    have h := rank_drop (fun (i : ↥T) y => f i y) l hi hb
      (fun i j => hz _ (hm i) j)
    rw [heq] at h
    exact h
  have h := hmax B hB
  unfold score at h
  rw [hc] at h
  have h₃ := mul_le_mul_of_nonneg_left
    (show (d B : ℝ) + t ≤ d T by exact_mod_cast hlower) ht.le
  rw [Fintype.card_coe]
  linarith

end LogRank.Mail
