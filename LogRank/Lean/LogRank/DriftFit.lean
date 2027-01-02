module

public import LogRank.DriftMonitor

/-! The retained measurements are made on exact sign differences in a single physical alphabet. -/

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

open WeightToll (bill)
variable {T : X → Finset Y} {g : X → Y → Bool}
    {K m n q e p l a : ℕ} {f : X → Y → Key Z d → ℝ}
    {F : X → Y → Matrix (Key Z d) H ℝ}

def Recorded (g : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ)
    (T : X → Finset Y) (b m k G : ℕ)
    (f : X → Y → Key Z d → ℝ) (F : X → Y → Matrix (Key Z d) H ℝ)
    (β D : ℝ) (K j c l B : ℕ) : Prop :=
  ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ)
    (φ : Morph w (2*G) z u z' d) (U : Matrix (Key V d) (Key Z d) ℝ)
    (T' : X → Finset Y), Ribbon.Counts (reserve K) j T T' ∧
    RangeOK u (2*G) ∧ Width B (c+(l+6)*j) u z' ∧
    (∀ x, en (bill b (2*G) u (z' x)) ≤ (β^2)^j *
      (en (bill b (2*G) w (z x)) + (j:ℝ)*((b:ℝ)^2*(K:ℝ)^4001))) ∧
    Frame φ U β j ∧ ∀ x, ∀ y ∈ T' x,
      let h := damp V d D *ᵥ φ.op *ᵥ f x y
      Normalized g (D • z') T' b m k x y h ∧
      ∃ P : Op V d, Shrink (U * F x y) (regularizer K) P ∧
        ∀ (L : Type) [Fintype L] (A : Matrix (Key V d) L ℝ), Contractive A →
        (∀ i, A.col i ∈ pos u (2*G) (D • z') x) →
        ∀ (s : ℕ), s ≤ j → (s:ℝ) ≤ D →
          en (read A (concat h h + correction g b m x y • h) s) ≤
            coefficient K d j * penalty P A

theorem transport {x : X} {y : Y} {f₀ : Key Z d → ℝ} {T' : X → Finset Y}
    (hD : 1 ≤ D) (φ : Morph w G z u z' d)
    (h : Normalized g z T b m k x y f₀) (hy : y ∈ T x) :
    Normalized g (D • z') T' b m k x y (damp V d D *ᵥ φ.op *ᵥ f₀) := by
  let e := φ.toRecoding.chain (Recoding.enlarge z' d hD)
  rw [mulVec_mulVec]
  change Normalized _ _ _ _ _ _ _ _ (e.op *ᵥ f₀)
  refine ⟨e.degree h.degree,(e.at_zero _).trans h.at_zero,(e.energy _).trans h.energy,?_,?_⟩
  · intro i
    rw [e.eval]
    exact h.values i
  intro _ i
  rw [e.eval]
  exact h.exact_on hy i

end LogRank.Drift
