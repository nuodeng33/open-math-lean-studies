import IsoFrameBridge
import IsoInvariant
import IsoStar

noncomputable section

namespace IsoFrame.Bridge

open scoped Classical

variable {I : Type*} [Fintype I] [LinearOrder I]
variable (s d : ℤ) (hs : s ≠ 0) (hd : d ≠ 0)

def edgeA (t i j : I) : ℂ := if i = t ∨ j = t then s else 1
def edgeB (t i j : I) : ℂ :=
  if i = t ∨ j = t then 1 / (2 * (d : ℂ)) else 1 / (2 * (s : ℂ)^2 * d)

include hs hd

theorem pure_monomial (σ : Iso.Matching I) (x : I → L) :
    IsoInvariant.monomial (fun _ _ => 1) (fun _ _ => 1 / (2 * (s : ℂ)^2 * d)) σ
      (fun i => X s d (x i)) = ↑(Iso.diagram Marked.pair s d σ x) := by
  simp only [IsoInvariant.monomial, pair_XX s d hs hd, X_fst, Iso.diagram, Iso.legs,
    Iso.singles, Int.cast_mul, Int.cast_prod]

theorem star_monomial (t : I) (σ : Iso.Matching I) (x : I → L) :
    IsoInvariant.monomial (edgeA s t) (edgeB s d t) σ
      (fun i => if i = t then Y d (x i) else X s d (x i)) =
      ↑(Iso.starDiagram Marked.pair s d t σ x) := by
  rw [IsoInvariant.monomial, Iso.starDiagram, Int.cast_mul, Int.cast_prod, Int.cast_prod]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ σ.val i := (Iso.mem_edges.mp hi).ne
    by_cases hit : i = t
    · have hjt : σ.val i ≠ t := fun h => hij (hit.trans h.symm)
      simp only [edgeA, edgeB, ite_eq_left (Or.inl hit), ite_eq_left hit, ite_eq_right hjt]
      exact phi_YX s d hs hd _ _
    by_cases hjt : σ.val i = t
    · simp only [edgeA, edgeB, ite_eq_left (Or.inr hjt), ite_eq_right hit, ite_eq_left hjt]
      exact phi_XY s d hs hd _ _
    have hn : ¬(i = t ∨ σ.val i = t) := not_or.mpr ⟨hit, hjt⟩
    simp only [edgeA, edgeB, ite_eq_right hn, ite_eq_right hit, ite_eq_right hjt]
    exact pair_XX s d hs hd _ _
  · apply Finset.prod_congr rfl
    intro i _
    by_cases hit : i = t
    · rw [ite_eq_left hit, ite_eq_left hit, Y_fst]
    · rw [ite_eq_right hit, ite_eq_right hit, X_fst]

/-- Decomposition on integral classes in the high-degree factors. -/
theorem expansion_pure {F : IsoInvariant.Form ℂ I} (h : IsoInvariant.SOFixed F)
    (hc : Fintype.card I ≤ 20) :
    ∃ c : Iso.Matching I → ℂ, ∀ x : I → L,
      F (fun i => X s d (x i)) = ∑ σ, c σ * ↑(Iso.diagram Marked.pair s d σ x) := by
  obtain ⟨c, he⟩ := IsoInvariant.expansion h hc (fun _ _ => 1)
    (fun _ _ => 1 / (2 * (s : ℂ)^2 * d)) (by simp)
  refine ⟨c, fun x => ?_⟩
  rw [he]
  exact Finset.sum_congr rfl fun σ _ => congrArg (c σ * ·) (pure_monomial s d hs hd σ x)

/-- Decomposition on integral classes with one distinguished low-degree factor. -/
theorem expansion_star (t : I) {F : IsoInvariant.Form ℂ I} (h : IsoInvariant.SOFixed F)
    (hc : Fintype.card I ≤ 20) :
    ∃ c : Iso.Matching I → ℂ, ∀ x : I → L,
      F (fun i => if i = t then Y d (x i) else X s d (x i)) =
        ∑ σ, c σ * ↑(Iso.starDiagram Marked.pair s d t σ x) := by
  have ha (i j : I) (_ : i < j) : edgeA s t i j ≠ 0 := by
    unfold edgeA
    split
    · exact_mod_cast hs
    · exact one_ne_zero
  obtain ⟨c, he⟩ := IsoInvariant.expansion h hc (edgeA s t) (edgeB s d t) ha
  refine ⟨c, fun x => ?_⟩
  rw [he]
  exact Finset.sum_congr rfl fun σ _ => congrArg (c σ * ·) (star_monomial s d hs hd t σ x)

end IsoFrame.Bridge
