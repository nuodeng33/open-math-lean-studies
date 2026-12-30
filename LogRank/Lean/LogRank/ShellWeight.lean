module

public import LogRank.ShellWeightMoment

/-! Fourier-positive weights with a second-moment lower bound on the cube. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Matrix Fork Halo Layers
open scoped Classical

variable {r : ℕ}

variable {B O E : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ}

theorem affinity_bounds {a t : ℝ} {C : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ}
    (hb : B.PosSemidef) (hs : B*B = O) (hO : ∀ i, O i i = 1)
    (hm : Angle.mass C ≤ a * Fintype.card (Fin r → ZMod 2))
    (ht : 0 ≤ t)
    (h : t * (r : ℝ) * Fintype.card (Fin r → ZMod 2) ≤ (C * totalTwist B).trace) :
    ∃ w : (Fin r → ZMod 2) → (Fin r → ZMod 2) → ℝ,
      (∀ i j, 0 ≤ w i j) ∧ (∑ i, ∑ j, w i j) = 1 ∧
      (∀ x, 0 ≤ ∑ i, ∑ j, w i j * walshChar x (i+j)) ∧
      (∑ x, ∑ i, ∑ j, w i j * walshChar x (i+j)) ≤ (O.rank : ℝ) ∧
      (t * (r:ℝ))^2 ≤ a * (∑ i, ∑ j, w i j * R (i+j)^2) :=
  ⟨pairWeight B, pairWeight_nonneg B, pairWeight_sum hb hs hO,
    pairWeight_fourier hb, pairWeight_mass hb hs hO, pairWeight_affinity hb hm ht h⟩

theorem weight_bounds {a : ℝ} (E O : Matrix (Fin r → ZMod 2) (Fin r → ZMod 2) ℝ)
    (ha : 0 < a) (he : E.PosSemidef) (ho : O.PosSemidef)
    (hE : ∀ i, E i i = 1) (hO : ∀ i, O i i = 1)
    (h : ∀ j : Fin r, (a • E - signChange (cubeTable r) (some j) O).PosSemidef) :
    ∃ w : (Fin r → ZMod 2) → (Fin r → ZMod 2) → ℝ,
      (∀ i j, 0 ≤ w i j) ∧ (∑ i, ∑ j, w i j) = 1 ∧
      (∀ x, 0 ≤ ∑ i, ∑ j, w i j * walshChar x (i+j)) ∧
      (∑ x, ∑ i, ∑ j, w i j * walshChar x (i+j)) ≤ (O.rank : ℝ) ∧
      (r:ℝ)^2 ≤ a * (∑ i, ∑ j, w i j * R (i+j)^2) := by
  obtain ⟨D,hd,hs⟩ := Angle.root_exists ho
  exact ⟨pairWeight D, pairWeight_nonneg D, pairWeight_sum hd hs hO,
    pairWeight_fourier hd, pairWeight_mass hd hs hO, pairWeight_second ha he hd hs hE hO h⟩

end LogRank.Shell
