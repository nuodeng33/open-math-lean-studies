module

public import LogRank.EquinoxTail

/-! One and the same pair of finite lists for all the tests and both sides. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Equinox

open Finset Real
open scoped Classical
open Matrix Angle Compression LogRankConjecture Volume Subtable
variable {X Y H Z J : Type} {f : X → Y → Bool}
  {U V : Finset X} {T W : Finset Y} {L A B c : ℝ} {r n k : ℕ}


open Moment
variable [Fintype H] [Fintype J] {x : X → H → ℝ} {y : Y → H → ℝ}

def Typical (L : ℝ) (U : Finset X) (x : X → H → ℝ) : Prop :=
  ∀ {J : Type} [Fintype J] (D : Matrix J H ℝ), Contractive D →
    ∀ b : ℝ, 0 < b →
      let a := √(Moment.avg U (fun i => test D (x i)))
      ((U.filter fun i => a + b < √(test D (x i))).card:ℝ) ≤
        U.card * exp (2-L*b^2/2) ∧
      ((U.filter fun i => √(test D (x i)) < a - b).card:ℝ) ≤
        U.card * exp (2-L*b^2/2)

structure Tied (f : X → Y → Bool) (L : ℝ) (U : Finset X) (T : Finset Y)
    (x : X → H → ℝ) (y : Y → H → ℝ) : Prop extends Aligned f U T x y where
  peak : Peak f L U T
  first : ∀ i ∈ U, en (x i) ≤ 1+2/L
  second : ∀ j ∈ T, en (y j) ≤ 1+2/L
  identical : ∀ {J : Type} [Fintype J] (D : Matrix J H ℝ), Contractive D →
    Moment.avg U (fun i => test D (x i)) = Moment.avg T (fun j => test D (y j))
  pure : ∀ i ∈ U, Moment.avg U (fun j => (x j ⬝ᵥ x i)^2) = ((norm f U T)⁻¹)^2
  pure' : ∀ j ∈ T, Moment.avg T (fun i => (y i ⬝ᵥ y j)^2) = ((norm f U T)⁻¹)^2
  rows : Typical L U x
  cols : Typical L T y
  both : ∀ (V : Finset X) (W : Finset Y), V.Nonempty → W.Nonempty → V ⊆ U → W ⊆ T →
    ∀ {J : Type} [Fintype J] (D : Matrix J H ℝ), Contractive D →
      |√(Moment.avg V (fun i => test D (x i))) - √(Moment.avg W (fun j => test D (y j)))| ≤
        √((4 + 2 * penalty U V T W)/L)

theorem tie (hp : Peak f L U T) (h : Aligned f U T x y) : Tied f L U T x y := by
  refine ⟨h,hp,h.left_cap hp,h.right_cap hp,fun {_} {_} _ hd => h.same hd,h.purity,?_,?_,?_,?_⟩
  · intro j hj
    rw [← swap_norm f U T]
    exact h.swap.purity j hj
  · intro _ _ _ hd b hb
    exact h.measure hp hd hb
  · intro _ _ _ hd b hb
    exact h.swap.measure hp.swap hd hb
  · intro V W hv hw hi hj _ _ _ hd
    exact h.cover hp hv hw hi hj hd

end LogRank.Equinox
