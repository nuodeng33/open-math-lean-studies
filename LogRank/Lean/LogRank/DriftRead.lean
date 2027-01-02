module

public import LogRank.DriftPass
public import LogRank.RillRunFit

/-! The supported cut controls genuine sign-square readings after the dilation and the entire change of coordinates. -/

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

variable {F : X → Y → Matrix (Key Z d) H ℝ} {T : X → Finset Y}
    {U : Matrix (Key V d) (Key Z d) ℝ} {φ : Morph w G z u z' d}
    {f : X → Y → Key Z d → ℝ} {a : X → Y → ℝ}

def cost (d j : ℕ) (τ ξ : ℝ) (C : Matrix H L ℝ) (R : Matrix I L ℝ) :=
  (normPrice d)^2 * (4*(2^j-1) * price τ ξ C R)

theorem Closed.reading
    (ht : Closed φ U (fun x y => testColumn (f x y) (a x y)) F T D τ ξ j)
    (hD : 1 ≤ D) (x : X) (y : Y) (hy : y ∈ T x)
    (A : Matrix (Key V d) L ℝ) (hc : Contractive A)
    (hp : ∀ i, A.col i ∈ pos u G (D • z') x)
    (C : Matrix H L ℝ) (s : ℕ) (hs : s ≤ j) (hD' : (s:ℝ) ≤ D) :
    let q := damp V d D *ᵥ φ.op *ᵥ f x y
    en (read A (concat q q + a x y • q) s) ≤
      cost d j τ ξ C (A - U * F x y * C) := by
  have he (i) : (damp V d D * A).col i ∈ pos u G z' x :=
    damp_pos _ _ _ _ (zero_lt_one.trans_le hD).ne' (hp i)
  have hv := ht x y hy L A hc he C s hs hD'
  simp only [testColumn,Square.scalarColumn_measure,φ.read,φ.quad,
    scale_read,mulVec_add,mulVec_smul,scale_concat] at hv
  rw [inv_pow,inv_mul_le_iff₀ (sq_pos_of_pos (normPrice_pos _))] at hv
  exact hv

end LogRank.Drift
