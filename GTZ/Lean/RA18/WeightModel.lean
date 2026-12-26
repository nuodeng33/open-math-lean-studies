module

public import RA18.Model
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Real row systems with arbitrary positive weights. The comparison
uses a single set of exactly r rows, fixed before the input vector. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {n r : ℕ}

/-- Minimum directional energy of the selected rows is measured
relative to the given weighted covariance. -/
def Wins (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (I : Finset ι) : Prop :=
  ∀ x : Fin r → ℝ, ∑ i, w i * ((A *ᵥ x) i)^2 ≤ ∑ i ∈ I, ((A *ᵥ x) i)^2

def Selects (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) : Prop :=
  ∃ I : Finset ι, I.card = r ∧ Wins A w I

def Weighted (r : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ] (A : Matrix κ (Fin r) ℝ) (w : κ → ℝ),
    Function.Injective A.mulVec → (∀ i, 0 < w i) → ∑ i, w i ≤ 1 → Selects A w

theorem original_of_weighted (h : ∀ r : ℕ, 1 ≤ r → Weighted r) : Original := by
  intro n r hr hn A hA
  have hi : Function.Injective A.mulVec := by
    intro x y he
    have he' := congrArg Aᵀ.mulVec he
    simpa only [mulVec_mulVec,hA,one_mulVec] using he'
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw : (∑ _ : Fin n, (n : ℝ)⁻¹) ≤ 1 := by
    simp [hp.ne']
  obtain ⟨I,hI,hw'⟩ := h r hr A (fun _ => (n : ℝ)⁻¹) hi (fun _ => by positivity) hw
  refine ⟨⟨I,hI⟩,(valid_iff _ _).mpr (fun x => ?_)⟩
  have hz := hw' x
  rw [← mul_sum,show (∑ i, ((A *ᵥ x) i)^2) = sq x from isometry_sq hA x,
    inv_mul_le_iff₀ hp] at hz
  exact hz

open scoped MatrixOrder in
theorem whiten (A : Frame n r) (hi : Function.Injective A.mulVec) :
    ∃ B : Frame n r, Bᵀ * B = 1 ∧ ∃ C : Frame r r, A = B * C ∧
      ∀ i j, A i = A j → B i = B j := by
  let G := Aᵀ * A
  have hg : G.PosDef := by
    rw [show G = Aᴴ * A by rw [conjTranspose_eq_transpose_of_trivial]]
    exact PosDef.conjTranspose_mul_self A hi
  let C := CFC.sqrt G
  have hC : C * C = G := CFC.sqrt_mul_sqrt_self G hg.posSemidef.nonneg
  have hs : Cᵀ = C := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have hu : IsUnit C.det := by
    apply (Matrix.isUnit_iff_isUnit_det C).mp
    exact isUnit_of_mul_isUnit_left (x := C) (y := C) (by rw [hC]; exact hg.isUnit)
  refine ⟨A * C⁻¹, ?_, C, ?_, ?_⟩
  · rw [transpose_mul,transpose_nonsing_inv,hs,← Matrix.mul_assoc,Matrix.mul_assoc _ Aᵀ]
    change C⁻¹ * G * C⁻¹ = _
    rw [← hC,← Matrix.mul_assoc,nonsing_inv_mul _ hu,one_mul,mul_nonsing_inv _ hu]
  · rw [Matrix.mul_assoc,nonsing_inv_mul _ hu,Matrix.mul_one]
  intro i j he
  funext k
  simp only [Matrix.mul_apply,he]

/-- Applying the original isometry result to an arbitrary full-column
matrix selects distinct row *values*. This is useful when labels repeat. -/
theorem uniform (h : Claim n r) (A : Frame n r) (hi : Function.Injective A.mulVec) :
    ∃ σ : Fin r → Fin n, Function.Injective (fun j => A (σ j)) ∧
      ∀ x, sq (A *ᵥ x) ≤ (n:ℝ) * ∑ j : Fin r, ((A *ᵥ x) (σ j))^2 := by
  obtain ⟨B,hB,C,he,hc⟩ := whiten A hi
  obtain ⟨I,hI⟩ := h B hB
  let σ := fun j => (order I j).val
  refine ⟨σ, ?_,fun x => ?_⟩
  · intro i j hij
    by_contra hne
    exact hI.1 (Matrix.det_zero_of_row_eq hne (hc (σ i) (σ j) hij))
  have hu := (inverse_iff (block B I) (Nat.cast_nonneg n)).mp hI (C *ᵥ x)
  rw [he,← mulVec_mulVec,isometry_sq hB]
  exact hu

end RA18.Weight
