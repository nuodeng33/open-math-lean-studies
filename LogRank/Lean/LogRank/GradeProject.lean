module

public import LogRank.GradeBroad

/-! Two orthogonal projections onto the graded moment spaces. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable [Fintype Z] (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (x : X)

def E₀ : Matrix (Key Z d) (Key Z d) ℝ :=
  (Classical.choice (Angle.frameOfSpace (broad w G z x))).op

def F₀ : Matrix (Key Z d) (Key Z d) ℝ :=
  (Classical.choice (Angle.frameOfSpace (pos w G z x))).op

theorem E₀_symm : (E₀ (d := d) w G z x)ᵀ = E₀ w G z x :=
  (Classical.choice (Angle.frameOfSpace (broad w G z x))).trans

theorem F₀_symm : (F₀ (d := d) w G z x)ᵀ = F₀ w G z x :=
  (Classical.choice (Angle.frameOfSpace (pos w G z x))).trans

theorem E₀_idem : E₀ (d := d) w G z x * E₀ w G z x = E₀ w G z x :=
  (Classical.choice (Angle.frameOfSpace (broad w G z x))).idem

theorem F₀_idem : F₀ (d := d) w G z x * F₀ w G z x = F₀ w G z x :=
  (Classical.choice (Angle.frameOfSpace (pos w G z x))).idem

theorem E₀_short : Contractive (E₀ (d := d) w G z x) :=
  proj_contractive (E₀_symm ..) (E₀_idem ..)

theorem F₀_short : Contractive (F₀ (d := d) w G z x) :=
  proj_contractive (F₀_symm ..) (F₀_idem ..)

theorem E₀_mem (v : Key Z d → ℝ) : E₀ w G z x *ᵥ v ∈ broad w G z x :=
  (Classical.choice (Angle.frameOfSpace (broad w G z x))).image.le ⟨v,rfl⟩

theorem F₀_mem (v : Key Z d → ℝ) : F₀ w G z x *ᵥ v ∈ pos w G z x :=
  (Classical.choice (Angle.frameOfSpace (pos w G z x))).image.le ⟨v,rfl⟩

theorem E₀_fix {v : Key Z d → ℝ} (hv : v ∈ broad w G z x) : E₀ w G z x *ᵥ v = v :=
  (Classical.choice (Angle.frameOfSpace (broad w G z x))).fix hv

theorem F₀_fix {v : Key Z d → ℝ} (hv : v ∈ pos w G z x) : F₀ w G z x *ᵥ v = v :=
  (Classical.choice (Angle.frameOfSpace (pos w G z x))).fix hv

theorem E₀_dot {u : Key Z d → ℝ} (hu : u ∈ broad w G z x) (v : Key Z d → ℝ) :
    u ⬝ᵥ (E₀ w G z x *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec,← mulVec_transpose,E₀_symm,E₀_fix w G z x hu]

theorem E₀_eval (i : X) (v : Key Z d → ℝ) :
    Jet.eval (z i-z x) ⬝ᵥ (E₀ w G z x *ᵥ v) = Jet.eval (z i-z x) ⬝ᵥ v :=
  E₀_dot w G z x (space_le w G z x (eval_mem _ _ _)) v

theorem E₀_empty (v : Key Z d → ℝ) :
    (E₀ w G z x *ᵥ v) (empty Z d) = v (empty Z d) := by
  rw [← one_dot (E₀ w G z x *ᵥ v),E₀_dot w G z x (space_le w G z x (one_mem _ _)),one_dot]

theorem E₀_high (v : Key Z d → ℝ) (a : Key Z d) (ha : G < wt w a) :
    (E₀ w G z x *ᵥ v) a = v a := by
  have hu : (Pi.single a 1 : Key Z d → ℝ) ∈ broad w G z x := by
    apply broad_high
    intro i hi
    exact Pi.single_eq_of_ne (show i ≠ a by rintro rfl; omega) _
  simpa using E₀_dot w G z x hu v

theorem E₀_low {v : Key Z d → ℝ} (hv : Low w G v) : Low w G (E₀ w G z x *ᵥ v) :=
  fun a ha => (E₀_high w G z x v a ha).trans (hv a ha)

end LogRank.Grade
