module

public import StructureCompetition.Transition45.SectionRank

/-! Strict sign regions are open convex cones. Their visible labels are constant. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} {W : P → Shape} {p : P} {σ : Signs} {x : Shape}

def included (σ : Signs) : Site → Prop
  | .inl (.inl _) => True
  | .inl (.inr _) => σ 0
  | .inr j => σ j.succ

theorem chamber.visible_iff (h : chamber σ (W p)) (i : Sigma Tag) :
    Transition45.visible (active W) p i ↔ included σ i.1 := by
  rcases i with ⟨((j|j)|j),i⟩
  · exact Iff.rfl
  · exact h.positive 0
  exact h.positive j.succ

theorem chamber_open (σ : Signs) : IsOpen {x | chamber σ x} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y in 𝓝 x, ∀ i, if σ i then 0 < y i else y i < 0
  refine eventually_all.mpr fun i => ?_
  have h := (show chamber σ x from hx) i
  have ht : Tendsto (fun y : Shape => y i) (𝓝 x) (𝓝 (x i)) :=
    (continuous_apply i).continuousAt
  split at h
  next hi =>
    simp only [hi,↓reduceIte]
    exact ht.eventually (eventually_gt_nhds h)
  next hi =>
    simp only [hi]
    exact ht.eventually (eventually_lt_nhds h)

theorem chamber_convex (σ : Signs) : Convex ℝ {x | chamber σ x} := by
  intro x hx y hy a b ha hb hab i
  have h := (show chamber σ x from hx) i
  have k := (show chamber σ y from hy) i
  have pos : 0 < a ∨ 0 < b := by by_contra! bad;linarith
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  split at h <;> rename_i he
  · simp only [he,↓reduceIte] at k ⊢
    rcases pos with hp|hp
    · exact add_pos_of_pos_of_nonneg (mul_pos hp h) (mul_nonneg hb k.le)
    exact add_pos_of_nonneg_of_pos (mul_nonneg ha h.le) (mul_pos hp k)
  simp only [he] at k ⊢
  rcases pos with hp|hp
  · exact add_neg_of_neg_of_nonpos (mul_neg_of_pos_of_neg hp h) (mul_nonpos_of_nonneg_of_nonpos hb k.le)
  exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos ha h.le) (mul_neg_of_pos_of_neg hp k)

end
end StructureCompetition.Transition45
