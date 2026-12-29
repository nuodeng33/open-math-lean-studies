module

public import LogRank.SwapDualExtend

/-! A test against every signed vector weight, with the anchor fixed first. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] [Fintype X]
  {a : X → I → ℝ} {g : X → J → ℝ} {x : X}

def response (a : X → I → ℝ) (x : X) : (X → I → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, v i ⬝ᵥ (a i - a x)
  map_add' u v := by simp only [Pi.add_apply,add_dotProduct,sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply,smul_dotProduct,smul_sum,RingHom.id_apply]

def test (a : X → I → ℝ) (g : X → J → ℝ) (x : X) :
    (X → I → ℝ) →ₗ[ℝ] Matrix I (I × J) ℝ where
  toFun v := ∑ i, vecMulVec (a i) (tensor (v i) (g i-g x))
  map_add' u v := by
    ext l p
    simp only [Matrix.sum_apply,Pi.add_apply,vecMulVec_apply,tensor,Matrix.add_apply,
      add_mul,mul_add,sum_add_distrib]
  map_smul' c v := by
    ext l p
    simp only [Matrix.sum_apply,Pi.smul_apply,vecMulVec_apply,tensor,Matrix.smul_apply,
      RingHom.id_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem response_at (a : X → I → ℝ) (x i : X) (v : I → ℝ) :
    response a x (Pi.single i v) = v ⬝ᵥ (a i-a x) := by
  change (∑ t, (Pi.single i v : X → I → ℝ) t ⬝ᵥ (a t-a x)) = _
  rw [sum_eq_single i]
  · simp
  · intro b _ hb
    simp [hb]
  simp

omit [Fintype I] [Fintype J] in
theorem test_at (a : X → I → ℝ) (g : X → J → ℝ) (x i : X) (v : I → ℝ) :
    test a g x (Pi.single i v) = vecMulVec (a i) (tensor v (g i-g x)) := by
  change (∑ t, vecMulVec (a t) (tensor ((Pi.single i v : X → I → ℝ) t) (g t-g x))) = _
  rw [sum_eq_single i]
  · simp
  · intro b _ hb
    ext
    simp [hb,vecMulVec_apply,tensor]
  simp

def Bound (a : X → I → ℝ) (g : X → J → ℝ) (x : X) (s : ℝ) :=
  ∀ v, response a x v ≤ s * nuclear (test a g x v)

end LogRank.SwapDual
