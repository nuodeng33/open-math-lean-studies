module

public import LogRank.DriftResponse

/-! Separate the isometry on words from the scale charged along a whole sequence of measurements. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

theorem damp_product (Z : Type) [Fintype Z] (d : ℕ) (a b : ℝ) :
    damp Z d (a*b) = damp Z d a * damp Z d b := by
  ext i j
  simp only [damp,diagonal_mul_diagonal,mul_pow,mul_inv]

theorem damp_unit (Z : Type) [Fintype Z] (d : ℕ) :
    damp Z d 1 = 1 := by simp [damp]

theorem damp_J (Z : Type) [Fintype Z] (d : ℕ) (a : ℝ) :
    damp (W Z d) d a * J Z d = J Z d * damp Z d a := by
  ext i j
  rw [damp_mul,mul_damped]
  by_cases hi : i = old j
  · subst i
    rw [old_length,mul_comm]
  simp [J,hi]

structure Frame (φ : Morph w G z u z' d)
    (U : Matrix (Key V d) (Key Z d) ℝ) (β : ℝ) (j : ℕ) : Prop where
  iso : ∀ v, Uᵀ *ᵥ U *ᵥ v = v
  scale : φ.op = U * damp Z d (β^j)

theorem Frame.ident (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (β : ℝ) (d : ℕ) :
    Frame (Morph.ident w G z d) 1 β 0 := by
  constructor
  · intro v; rw [transpose_one,one_mulVec,one_mulVec]
  · rw [pow_zero,damp_unit,one_mul]; rfl

theorem Frame.pull {φ : Morph w G z u z' d}
    {U : Matrix (Key V d) (Key Z d) ℝ} (h : Frame φ U β j) :
    φ.opᵀ * U = damp Z d (β^j) := by
  apply Matrix.mulVec_injective
  funext v
  rw [h.scale,transpose_mul,damp_symm,← mulVec_mulVec,← mulVec_mulVec,h.iso]

theorem Frame.step {R : X → Op Z d}
    {φ : Morph (Grade.next w G) G (enlarge w G z γ β R S) u z' d}
    {U : Matrix (Key V d) (Key (W Z d) d) ℝ}
    (h : Frame φ U β j) (hβ : 1 ≤ β) :
    Frame ((move w G z γ R S hβ).chain φ) (U * J Z d) β (j+1) := by
  constructor
  · intro v
    rw [transpose_mul,← mulVec_mulVec,← mulVec_mulVec,h.iso,J_left]
  change φ.op * (J Z d * damp Z d β) = _
  rw [h.scale,← Matrix.mul_assoc (U * _),Matrix.mul_assoc U (damp _ _ _),damp_J,
    pow_succ,damp_product]
  simp only [Matrix.mul_assoc]

end LogRank.Drift
