module

public import LogRank.SwapBasisAct

/-! A diagonal identity and a crossed identity give every required uncentered readout. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapBasis

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt BlockQuad BlockComm ColumnCost
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] {a : X → I → ℝ} {g : X → J → ℝ}
  {x : X} {D : J → Matrix I I ℝ}
variable {R : Matrix (I × J) (I × J) ℝ}

/-- The matching and crossed identities refer to the same row and the same map. -/
def Matches (a : X → I → ℝ) (g : X → J → ℝ) (x : X)
    (R : Matrix (I × J) (I × J) ℝ) : Prop :=
  ∀ i v, (tensor (a i) (g x) ⬝ᵥ (R *ᵥ tensor v (g x)) = v ⬝ᵥ a i) ∧
    (tensor (a i) (g x) ⬝ᵥ (R *ᵥ tensor v (g i)) = v ⬝ᵥ a x)

theorem Matches.reads (h₀ : Matches a g x R) : Reads a g x (acts R (g x)) := by
  intro i v
  have he : tensor v (g i - g x) = tensor v (g i) - tensor v (g x) := by
    ext p
    simp only [tensor,Pi.sub_apply,mul_sub]
  rw [contract,he,mulVec_sub,dotProduct_sub,dotProduct_sub,(h₀ i v).1,(h₀ i v).2]
  ring

theorem Matches.ready (h₀ : Matches a g x R) (h₁ : Control R (g x) k) : Ready a g x k :=
  ⟨acts R (g x),h₀.reads,h₁.budget⟩

def Bounded (R : Matrix (I × J) (I × J) ℝ) (l : ℝ) : Prop :=
  ∀ u, (Rᵀ *ᵥ u) ⬝ᵥ (Rᵀ *ᵥ u) ≤ l * (u ⬝ᵥ u)

theorem Bounded.control (h₀ : Bounded R l) {w : J → ℝ} (hw : w ⬝ᵥ w = 1) :
    Control R w l := by
  intro u
  simpa only [BlockTilt.mul_dot,hw,mul_one] using h₀ (tensor u w)

end LogRank.SwapBasis
