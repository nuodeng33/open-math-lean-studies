module

public import LogRank.MailStableCore

/-! Restricting the row domain loses at least the number of independent
column-space functions that vanish on the restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Mail
open LogRankConjecture Module

variable {X Y U : Type} [Fintype X]

theorem col_finrank (f : X → Y → Bool) :
    finrank ℝ (Submodule.span ℝ (Set.range (col f))) = (commMatrix f).rank := by
  let e := WithLp.linearEquiv 2 ℝ (X → ℝ)
  rw [← e.finrank_map_eq,Submodule.map_span,← Set.range_comp]
  exact Matrix.finrank_span_range_col (commMatrix f)

theorem rank_drop (f : X → Y → Bool) (l : U → X)
    {t : ℕ} {b : Fin t → EuclideanSpace ℝ X}
    (hi : LinearIndependent ℝ b)
    (hb : ∀ j, b j ∈ Submodule.span ℝ (Set.range (col f)))
    (hz : ∀ u j, b j (l u) = 0) :
    (commMatrix (fun u => f (l u))).rank + t ≤ (commMatrix f).rank := by
  let V := Submodule.span ℝ (Set.range (col f))
  let p : V →ₗ[ℝ] (U → ℝ) :=
    { toFun := fun v u => v.val (l u)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let b' : Fin t → V := fun j => ⟨b j,hb j⟩
  have hli : LinearIndependent ℝ b' := LinearIndependent.of_comp V.subtype hi
  have hk : Submodule.span ℝ (Set.range b') ≤ p.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact LinearMap.mem_ker.mpr (funext fun u => hz u j)
  have h₀ : t ≤ finrank ℝ p.ker := by
    have h := Submodule.finrank_mono hk
    rwa [finrank_span_eq_card hli,Fintype.card_fin] at h
  have he : Submodule.span ℝ (Set.range (commMatrix (fun u => f (l u))).col) ≤ p.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact ⟨⟨col f y,Submodule.subset_span (Set.mem_range_self y)⟩,rfl⟩
  rw [← Matrix.finrank_span_range_col,← col_finrank f]
  exact (Nat.add_le_add (Submodule.finrank_mono he) h₀).trans_eq p.finrank_range_add_finrank_ker

end LogRank.Mail
