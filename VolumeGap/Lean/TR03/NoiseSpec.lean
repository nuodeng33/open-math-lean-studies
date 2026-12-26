module
public import TR03.Walsh

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {τ κ : Type*} [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ]

def clean (q : τ → Option κ) (J : Finset κ) : Matrix κ τ ℝ :=
  Matrix.of fun b i => if q i = some b ∧ b ∉ J then 1 else 0

def NoiseGoal (τ κ : Type*) [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] : Prop :=
  ∀ (q : τ → Option κ) (J : Finset κ) (a : ℝ) (C : Sq τ), 0 ≤ a →
    C.PosSemidef →
    (∀ i j, q i ≠ q j → C i j = 0) →
    (∀ b, b ∉ J → (univ.filter fun i => q i = some b).card ≤ 2) →
    (∀ i j b, q i = some b → q j = some b → C i i = C j j ∧ 2*a ≤ C i i + C i j) →
    (C - a • ((clean q J)ᵀ * clean q J)).PosSemidef

end TR03
