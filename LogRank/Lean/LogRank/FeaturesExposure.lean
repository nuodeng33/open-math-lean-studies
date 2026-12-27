module

public import LogRank.FeaturesSeparation
public import LogRank.FeaturesSquarefree
public import LogRank.Exposure

/-! A span test for exposure and a binomial bound on libraries
obtained by iterated exposure with Boolean features. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

open Module

variable {X Y I : Type} {A : Matrix X I ℝ} {S U : Finset X}

theorem exposes_row_iff [Fintype I] [DecidableEq X] :
    Exposes A S U ↔ ∃ x ∈ S, A.row x ∉ Submodule.span ℝ (A.row '' (↑(S \ U) : Set X)) := by
  constructor
  · rintro ⟨p,hp,⟨x,hx,hpx⟩,hs⟩
    rw [← Matrix.range_mulVecLin] at hp
    obtain ⟨c,rfl⟩ := hp
    refine ⟨x,hx,(row_span_separation _ _ _).mpr ⟨c,?_,hpx⟩⟩
    intro y hy
    obtain ⟨hy,hny⟩ := Finset.mem_sdiff.mp hy
    exact Classical.byContradiction fun hz => hny (hs y hy hz)
  rintro ⟨x,hx,hx'⟩
  obtain ⟨c,hc,hcx⟩ := (row_span_separation _ _ _).mp hx'
  refine ⟨A.mulVecLin c,?_,⟨x,hx,hcx⟩,fun y hy hne => ?_⟩
  · rw [← Matrix.range_mulVecLin]
    exact ⟨c,rfl⟩
  exact Classical.byContradiction fun h => hne (hc y (Finset.mem_sdiff.mpr ⟨hy,h⟩))

theorem scanRank_eq_row [Fintype I] (A : Matrix X I ℝ) (S : Finset X) :
    scanRank A S = finrank ℝ ↥(Submodule.span ℝ (A.row '' (S : Set X))) := by
  rw [scanRank,← Matrix.finrank_span_range_row]
  have he : Set.range (A.submatrix (Subtype.val : ↥S → X) id).row =
      A.row '' (S : Set X) := by
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨u,u.property,rfl⟩
    rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  rw [he]

theorem exposes_rank_iff [Fintype I] [DecidableEq X] :
    Exposes A S U ↔ scanRank A (S \ U) < scanRank A S := by
  refine ⟨Exposes.decrease,fun h => ?_⟩
  rw [scanRank_eq_row,scanRank_eq_row] at h
  rw [exposes_row_iff]
  by_contra! hn
  have hs : Submodule.span ℝ (A.row '' (S : Set X)) ≤
      Submodule.span ℝ (A.row '' (↑(S \ U) : Set X)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact hn x hx
  exact h.not_ge (Submodule.finrank_mono hs)

theorem features_exposes_iff [Fintype Y] [DecidableEq X] (f : X → Y → Bool) (d : ℕ) :
    Exposes (features f d) S U ↔
      ∃ c, (∀ t ∈ S \ U, featureEval f d c t = 0) ∧ ∃ x ∈ S, featureEval f d c x = 1 := by
  rw [exposes_row_iff]
  constructor
  · rintro ⟨x,hx,h⟩
    obtain ⟨c,hc,he⟩ := (features_separates_one f d _ x).mp h
    exact ⟨c,hc,x,hx,he⟩
  rintro ⟨c,hc,x,hx,he⟩
  exact ⟨x,hx,(features_separates_one f d _ x).mpr ⟨c,hc,he⟩⟩

theorem Detectable.binomial [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {P : Finset X → Prop} {d m : ℕ} (h : Detectable (features f d) P m) :
    Library P Finset.univ (m * ∑ j ∈ Finset.range (d+1), (bitMatrix f).rank.choose j) :=
  h.full.mono (Nat.mul_le_mul_left _ (features_rank_binomial f d))

end LogRank
