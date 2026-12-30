module

public import LogRank.ReadoutCatalog

/-! Select a large subtable with distinct rows and one fixed device. The original physical columns stay unchanged. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Readout

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StructureCompetition
variable {X Y I J K : Type} {r k d n m j : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ}

variable [Fintype X] [Nonempty X] [Fintype Y]
def cost (f : X → Y → Bool) (a b : ℝ) (j : ℕ) :=
  W (profiles (Y := Y) (a := a) (b := b)) (Mail.rows f) j

theorem pick (f : X → Y → Bool) (ha : 1 ≤ a) (hb : 2 ≤ b) (hj : 1 ≤ j)
    (h : cost f a b j < t) :
    ∃ (G : Type) (_ : Fintype G) (_ : Nonempty G) (σ : G → X) (D : Device Y a b),
      Function.Injective (f ∘ σ) ∧ Fintype.card (Set.range f) ≤ j * Fintype.card G ∧
      ∀ i, strategyErr profiles D ((bitMatrix f).row (σ i)) < t := by
  let _ := pool Y ha hb
  obtain ⟨T,hT,hc,hu⟩ := finite_cover (Mail.rows_compact f) (Mail.rows_nonempty f) hj h
  choose g hg using fun w : Set.range f => w.property
  have hw (w : Set.range f) : ∃ D ∈ T, strategyErr profiles D ((bitMatrix f).row (g w)) < t :=
    hu _ (Set.mem_range_self _)
  obtain ⟨D,U,hU,hm,hs⟩ := heavy hT hw hc
  refine ⟨↥U,inferInstance,hU.to_subtype,fun i => g i.val,D,?_,?_,fun i => hs _ i.property⟩
  · intro i j he
    exact Subtype.ext (Subtype.ext ((hg i.val).symm.trans (he.trans (hg j.val))))
  rwa [Fintype.card_coe]

omit [Fintype X] [Nonempty X] in
theorem margin (D : Device Y a b) (f : X → Y → Bool) (x : X)
    (h : strategyErr profiles D ((bitMatrix f).row x) < t) :
    ∃ (v : Fin D.n → ℝ) (u : Fin D.m → ℝ), v ⬝ᵥ v ≤ 1 ∧ u ⬝ᵥ u = 1 ∧
    (∀ y, (D.maps y *ᵥ v) ⬝ᵥ (D.maps y *ᵥ v) ≤ 1) ∧
    ∀ y, 1 - 2*t ≤ Paths.signed f x y * (u ⬝ᵥ (D.maps y *ᵥ v)) := by
  rw [strategyErr_eq_infDist_S,Metric.infDist_lt_iff
    (show (profiles D).Nonempty from ⟨_,midpoint D⟩)] at h
  obtain ⟨g,⟨v,u,hv,hu,hh,he⟩,hg⟩ := h
  refine ⟨v,u,hv,hu,hh,fun y => ?_⟩
  have hy := (dist_le_pi_dist ((bitMatrix f).row x) g y).trans_lt hg
  rw [Real.dist_eq,he,Matrix.row_apply,bitMatrix_apply] at hy
  obtain ⟨hl,hr⟩ := abs_lt.mp hy
  cases hn : f x y <;> norm_num [Paths.signed,hn] at hl hr ⊢ <;> linarith

end LogRank.Readout
