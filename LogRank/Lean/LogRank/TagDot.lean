module

public import LogRank.TagBase

/-! Evaluation and energy identities for the old coordinates. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}

open Jet Matrix Square Compression Filter Topology
variable {X J : Type} {t θ L R ε C : ℝ}

variable [Fintype Z] [Fintype J]

theorem up_dot (v : Key (Z ⊕ J) d → ℝ) (p : Key Z d → ℝ) :
    v ⬝ᵥ up J p = down v ⬝ᵥ p := Rounds.dot_place _ _ _

theorem up_en (J : Type) [Fintype J] (p : Key Z d → ℝ) : en (up J p) = en p :=
  Rounds.en_place _ _

theorem down_en (p : Key (Z ⊕ J) d → ℝ) : en (down p) ≤ en p := by
  have h := Angle.cs p (up J (down p))
  rw [up_dot] at h
  change (en (down p))^2 ≤ en p * en (up J (down p)) at h
  rw [up_en,sq] at h
  rcases (en_nn (down p)).eq_or_lt with he|he
  · rw [← he]
    exact en_nn _
  exact le_of_mul_le_mul_right h he

theorem up_eval (v : Z ⊕ J → ℝ) (p : Key Z d → ℝ) :
    Jet.eval v ⬝ᵥ up J p = Jet.eval (fun i => v (.inl i)) ⬝ᵥ p := by
  rw [up_dot,down_eval]

theorem eval_down (v : Z → ℝ) (p : Key (Z ⊕ J) d → ℝ) :
    Jet.eval v ⬝ᵥ down p = Jet.eval (Sum.elim v (0 : J → ℝ)) ⬝ᵥ p := by
  rw [up_eval_zero,dotProduct_comm _ p,up_dot,dotProduct_comm]

theorem raw_scale (L : ℝ) (z : Z → ℝ) (p : Key Z d → ℝ) :
    Jet.eval z ⬝ᵥ (damp Z d L *ᵥ p) = Jet.eval (L⁻¹ • z) ⬝ᵥ p := by
  refine sum_congr rfl fun a _ => ?_
  rw [damp_apply,eval_scaled,inv_pow]
  ring

def downL : (Key (Z ⊕ J) d → ℝ) →ₗ[ℝ] (Key Z d → ℝ) where
  toFun := down
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def downMat {I : Type} (H : Matrix (Key (Z ⊕ J) d) I ℝ) :
    Matrix (Key Z d) I ℝ := Matrix.of (fun a i => H (tagKey J a) i)

theorem down_contractive {I : Type} [Fintype I] {H : Matrix (Key (Z ⊕ J) d) I ℝ}
    (hc : Moment.Contractive H) : Moment.Contractive (downMat H) := by
  intro v
  exact (down_en (H *ᵥ v)).trans (hc v)

end LogRank.NilTest
