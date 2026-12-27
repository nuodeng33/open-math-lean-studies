module

public import Fourteen.TransferPattern
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Full dimension from the incidence table

Evaluate any affine relation on five selected points against the five selected forms
in order. At step `i` the earlier coefficients vanish by induction and the later terms
vanish by incidence, leaving a nonzero diagonal entry times the current coefficient.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Fourteen.Transfer

private lemma hom_relation (v : Fin 5 → Point) {s : Finset (Fin 5)} {w : Fin 5 → ℝ}
    (hw : ∑ j ∈ s, w j = 0) (hv : ∑ j ∈ s, w j • v j = 0) :
    ∑ j ∈ s, w j • hom (v j) = 0 := by
  funext k
  cases k using Fin.cases with
  | zero => simpa [Finset.sum_apply, hom] using hw
  | succ k =>
    simpa [Finset.sum_apply, hom] using congrFun hv k

namespace Certificate

variable {n : ℕ} {F : Type} (C : Certificate n F) {p : Fin n → Point} {L : F → Form}

lemma independent (h : C.Realizes p L) : AffineIndependent ℝ (p ∘ C.corners) := by
  rw [affineIndependent_iff]
  intro s w hw hv i
  have hh := hom_relation (p ∘ C.corners) hw hv
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro hi
    have hsum : ∑ j ∈ s, w j * L (C.walls i) (hom (p (C.corners j))) = 0 := by
      simpa only [map_sum, map_smul, smul_eq_mul, map_zero, Function.comp_apply] using
        congrArg (L (C.walls i)) hh
    have hterm (j : Fin 5) (hj : j ∈ s) (hne : j ≠ i) :
        w j * L (C.walls i) (hom (p (C.corners j))) = 0 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j hlt hj, zero_mul]
      · have hz := C.slack_zero h ((C.triangular i j hgt.le).trans (decide_eq_true hgt))
        rw [hz, mul_zero]
    rw [Finset.sum_eq_single i hterm (fun hn ↦ (hn hi).elim)] at hsum
    have hdiag : C.incident (C.walls i) (C.corners i) = false := by
      simpa only [lt_self_iff_false, decide_false] using C.triangular i i le_rfl
    exact (mul_eq_zero.mp hsum).resolve_right (C.slack_pos h hdiag).ne'

lemma full_dimensional (h : C.Realizes p L) :
    affineSpan ℝ (convexHull ℝ (Set.range p)) = ⊤ := by
  have htop : affineSpan ℝ (Set.range (p ∘ C.corners)) = ⊤ :=
    (C.independent h).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp)
  apply top_unique
  rw [← htop]
  apply affineSpan_mono
  rintro _ ⟨i, rfl⟩
  exact subset_convexHull ℝ _ (Set.mem_range_self (C.corners i))

end Certificate

variable {p : Fin 14 → Point} {L : Fin 20 → Form}

lemma independent (h : Pattern (hom ∘ p) L) : AffineIndependent ℝ (p ∘ corners) :=
  table.independent h

lemma full_dimensional (h : Pattern (hom ∘ p) L) :
    affineSpan ℝ (convexHull ℝ (Set.range p)) = ⊤ :=
  table.full_dimensional h

end Fourteen.Transfer
