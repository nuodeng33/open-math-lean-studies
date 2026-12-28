module

public import LogRank.GradeNormalizeFit

/-! A physically valid quadratic identity has no contribution from
the extra high-weight coordinates of the graded moment subspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Compression Rounds
open scoped Classical
variable {X Y Z I : Type} {k d B b m : ℕ} {w : Z → ℕ} {z : X → Z → ℝ}
    {g : X → Y → Bool} {T : X → Finset Y} {x : X} {y : Y} [Fintype Z]

theorem E₀_zero_of_low {P : Matrix (Key Z d) I ℝ}
    (hl : ∀ i, Low w B (P.col i)) (hp : E (d := d) z x * P = 0) :
    E₀ (d := d) w B z x * P = 0 := by
  ext a i
  have hi : E (d := d) z x *ᵥ P.col i = 0 := by
    change (E (d := d) z x * P).col i = 0
    rw [hp]
    rfl
  have hc : (E₀ (d := d) w B z x).col a ∈ broad w B z x := by
    rw [← mulVec_single_one]
    exact E₀_mem _ _ _ _ _
  obtain ⟨u,hu,he⟩ := hc
  have hh : E₀ (d := d) w B z x a = (E₀ (d := d) w B z x).col a :=
    congrArg (fun M : Square.Op Z d => M a) (E₀_symm w B z x).symm
  change E₀ (d := d) w B z x a ⬝ᵥ P.col i = 0
  rw [hh,(hl i).dot_congr he]
  have hv : u ⬝ᵥ (E (d := d) z x *ᵥ P.col i) = 0 := by rw [hi,dotProduct_zero]
  rwa [adjoint,E_symm,E_fix z x hu] at hv

theorem Low.testColumn {f : Key Z d → ℝ} (hl : Low w B f) (a : ℝ) (i : Unit) :
    Low w (2*B) ((Rounds.testColumn f a).col i) := by
  have hc : Low w (2*B) (Jet.concat f f) := by rw [two_mul]; exact hl.concat hl
  exact (hc.add ((hl.smul a).mono (by omega))).smul (normPrice d)⁻¹

theorem quadratic_of_degree {f : Key Z d → ℝ} (hd : 2*k ≤ d)
    (hl : Low w B f) (hn : Normalized g z T b m k x y f) :
    E₀ (d := d) w (2*B) z x * Rounds.testColumn f (correction g b m x y) = 0 :=
  E₀_zero_of_low (hl.testColumn _) (Square.quadratic_vanishes z x _ _ hn.degree hd hn.values)

theorem quadratic {f : Key Z (2*k) → ℝ} (hl : Low w B f)
    (hn : Normalized g z T b m k x y f) :
    E₀ (d := 2*k) w (2*B) z x * Rounds.testColumn f (correction g b m x y) = 0 :=
  quadratic_of_degree le_rfl hl hn

end LogRank.Grade
