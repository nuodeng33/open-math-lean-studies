module

public import LogRank.BlockMomentCost
public import LogRank.PairMomentOuter

/-! Measure the fourth moment away from an arbitrary list of matrices. No orthogonality of that list is required. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockFourth

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment PairLaw
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype Y]
  {f : X → Y → Bool} {a : X → I → ℝ} {B : Y → I → ℝ} {x : X}

def test (A : Matrix I I ℝ) (v : I → ℝ) := v ⬝ᵥ (A *ᵥ v)
def dot (A M : Matrix I I ℝ) := ∑ j, ∑ i, A j i * M j i

omit [Fintype Y] in
theorem dot_self (A : Matrix I I ℝ) : dot A A = mass A := by
  simp only [dot,mass_sum,sq]

def Fourth (B : Y → I → ℝ) (E : J → Matrix I I ℝ) (k : ℕ) : Prop :=
  ∀ M, (∀ j, dot M (E j) = 0) →
    mean (fun y => (test M (B y))^2) ≤ k*mass M

def direction (f : X → Y → Bool) (B : Y → I → ℝ) (x : X) (A : Matrix I I ℝ)
    (j : I) := mean fun y => Paths.signed f x y * test A (B y) * B y j

theorem dual (A : Matrix I I ℝ) (v : I → ℝ) :
    dot (slice f B x v) A =
      mean fun y => (Paths.signed f x y * (v ⬝ᵥ B y)) * test A (B y) := by
  simp only [dot,BlockMoment.slice,of_apply,← times',← sum_out]
  apply PairLaw.eq_of
  intro y
  simp only [test,dotProduct,Matrix.mulVec,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem align (A : Matrix I I ℝ) (v : I → ℝ) :
    dot (slice f B x v) A = direction f B x A ⬝ᵥ v := by
  rw [dual,dotProduct]
  unfold direction
  simp_rw [← times']
  rw [← sum_out]
  apply PairLaw.eq_of
  intro y
  rw [show v ⬝ᵥ B y = ∑ i, v i * B y i from rfl,mul_sum,sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end LogRank.BlockFourth
