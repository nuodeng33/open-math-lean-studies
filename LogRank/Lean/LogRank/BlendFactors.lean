module

public import LogRank.BlendSupport

/-! Any finite real factorization can be compressed to the exact real rank, with both Euclidean bounds preserved. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Blend

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression Grade LogRankConjecture
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a p : ℕ}
set_option exponentiation.threshold 70000


def Price (S : Matrix X Y ℝ) (A : ℝ) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (l : X → H → ℝ) (v : Y → H → ℝ),
    (∀ x, en (l x) ≤ 1) ∧ (∀ y, en (v y) ≤ A^2) ∧
    ∀ x y, l x ⬝ᵥ v y = S x y

variable [Fintype X] {S : Matrix X Y ℝ} {A : ℝ}

theorem Price.short (h : Price S A) :
    ∃ (d : ℕ) (l : X → Fin d → ℝ) (v : Y → Fin d → ℝ), d = S.rank ∧
      (∀ x, en (l x) ≤ 1) ∧ (∀ y, en (v y) ≤ A^2) ∧
      ∀ x y, l x ⬝ᵥ v y = S x y := by
  obtain ⟨H,inst,l,v,hl,hv,he⟩ := h
  let W := Submodule.span ℝ (Set.range l)
  obtain ⟨U⟩ := Angle.frameOfSpace W
  let a (y : Y) := U.op *ᵥ v y
  have ha (y : Y) : a y ∈ W := U.image.le ⟨v y,rfl⟩
  have hm (x y) : l x ⬝ᵥ a y = S x y := by
    have hi : l x ∈ W := Submodule.subset_span ⟨x,rfl⟩
    unfold a
    rw [dotProduct_mulVec,← mulVec_transpose,U.trans,U.fix hi,he]
  have hd : listRank a = S.rank := by
    rw [listRank_measure l a ha,show (fun y i => l i ⬝ᵥ a y) = S.col from
      funext fun y => funext fun i => hm i y]
    exact finrank_span_range_col S
  obtain ⟨D⟩ := Angle.frameOfSpace (Submodule.span ℝ (Set.range a))
  refine ⟨Module.finrank ℝ (Submodule.span ℝ (Set.range a)),fun x => D.Bᵀ *ᵥ l x,fun y => D.Bᵀ *ᵥ a y,hd,
    fun x => ((dim_frame_basis D).trans _).trans (hl x),
    fun y => ((dim_frame_basis D).trans _).trans ((dim_frame_short U _).trans (hv y)),?_⟩
  intro x y
  have hh : D.op *ᵥ a y = a y := D.fix (Submodule.subset_span ⟨y,rfl⟩)
  change (D.Bᵀ *ᵥ l x) ⬝ᵥ (D.Bᵀ *ᵥ a y) = _
  rw [dotProduct_mulVec,← mulVec_transpose,transpose_transpose,mulVec_mulVec]
  change (D.op *ᵥ l x) ⬝ᵥ a y = _
  rw [dotProduct_comm,dotProduct_mulVec,← mulVec_transpose,D.trans,hh,dotProduct_comm,hm]

end LogRank.Blend
