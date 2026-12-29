module

public import RankCompetition.TR05.JetRadial

/-!
A fixed space enlarged by two sets of initial coefficients, one of the values and one of all angular derivatives.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

open Polynomial RankCompetition.TR05.Group
variable {K Q : Type} [DecidableEq K] (H : Chart K Q)
    (U : Submodule ℝ (Q → ℝ)) (q l : ℕ) (p : K → ℝ[X])

def runColumns (l : ℕ) (F : Q → ℝ[X]) : Fin l → Q → ℝ :=
  fun j => term F j.val

def runAngles (q : ℕ) (p : K → ℝ[X]) : K × Fin q → Q → ℝ :=
  fun u => term (anglePoly H.mask p u.1) u.2.val

def window : Submodule ℝ (Q → ℝ) :=
  U ⊔ Submodule.span ℝ (Set.range (runColumns l (basePoly H.mask p))) ⊔
    Submodule.span ℝ (Set.range (runAngles H q p))

theorem old_window : U ≤ window H U q l p :=
  le_sup_left.trans le_sup_left

theorem window_base {j : ℕ} (h : j < l) :
    term (basePoly H.mask p) j ∈ window H U q l p := by
  let S := Submodule.span ℝ (Set.range (runColumns l (basePoly H.mask p)))
  exact (show S ≤ window H U q l p from le_sup_right.trans le_sup_left)
    (Submodule.subset_span ⟨⟨j,h⟩,rfl⟩)

theorem window_angle (k : K) {j : ℕ} (h : j < q) :
    term (anglePoly H.mask p k) j ∈ window H U q l p :=
  (show Submodule.span ℝ (Set.range (runAngles H q p)) ≤ window H U q l p from le_sup_right)
    (Submodule.subset_span ⟨⟨k,j,h⟩,rfl⟩)

theorem window_le {V : Submodule ℝ (Q → ℝ)} (hold : U ≤ V)
    (hf : ∀ j < l, term (basePoly H.mask p) j ∈ V)
    (hd : ∀ k j, j < q → term (anglePoly H.mask p k) j ∈ V) :
    window H U q l p ≤ V := by
  refine sup_le (sup_le hold (Submodule.span_le.mpr ?_)) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨j,rfl⟩; exact hf _ j.isLt
  rintro _ ⟨⟨k,j⟩,rfl⟩; exact hd k _ j.isLt

theorem window_mono : window H U q l p ≤ window H U q (l+1) p :=
  window_le _ _ _ _ _ (old_window ..) (fun _ h => window_base _ _ _ _ _ (by omega))
    (fun k _ h => window_angle _ _ _ _ _ k h)

theorem window_member [Fintype Q] {d : ℕ} (hd : d ≤ finrank ℝ (window H U q l p))
    (h : finrank ℝ (window H U q (l+1) p) ≤ d) :
    term (basePoly H.mask p) l ∈ window H U q l p := by
  rw [Submodule.eq_of_le_of_finrank_le (window_mono H U q l p) (h.trans hd)]
  exact window_base _ _ _ _ _ (by omega)

end RankCompetition.TR05.Jet
