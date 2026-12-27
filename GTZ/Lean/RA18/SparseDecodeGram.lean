module

public import RA18.SparseDecodeMenu
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The convex tests are principal-submatrix constraints on the projection. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Decoder
open Matrix Finset Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset ι} {U : Matrix ι (Fin r) ℝ}
    {f c : ι → ℝ}


variable {n : ℕ} {V : Frame n r} {J : Finset (Fin n)} {d : Fin n → ℝ}

def principal (V : Frame n r) (J : Finset (Fin n)) (d : Fin n → ℝ) : Prop :=
  ∀ u : Fin n → ℝ, (∀ i ∉ J, u i = 0) → (∑ i, d i * u i ^ 2) ≤ sq (Vᵀ *ᵥ u)

theorem allows_principal (hv : Vᵀ * V = 1) :
    Allows V J d ↔ principal V J d := by
  constructor
  · intro hp u hs
    rw [← isometry_sq hv (Vᵀ *ᵥ u)]
    apply hp u _ hs
    intro x
    change (u - V *ᵥ (Vᵀ *ᵥ u)) ⬝ᵥ (V *ᵥ x) = _
    rw [dotProduct_mulVec,← mulVec_transpose,mulVec_sub,mulVec_mulVec,hv,one_mulVec,
      sub_self,zero_dotProduct]
  intro hp u a hs ha
  have he := hp u hs
  let y := V *ᵥ (Vᵀ *ᵥ u)
  have hy : sq y = sq (Vᵀ *ᵥ u) := isometry_sq hv _
  have h₁ : u ⬝ᵥ y = sq y := by
    rw [hy,sq_dot]
    unfold y
    rw [dotProduct_mulVec,← mulVec_transpose]
  have h₂ : (u-a) ⬝ᵥ y = 0 := ha (Vᵀ *ᵥ u)
  rw [sub_dotProduct,h₁] at h₂
  have h₃ := sq_nonnegative (a-y)
  rw [sq_dot,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm y a,
    ← sq_dot,← sq_dot] at h₃
  linarith only [h₂,h₃,hy,he]

theorem change_basis {B : Matrix ι (Fin r) ℝ} {D : Frame r r} (h : B = U * D)
    (hb : Function.Injective B.mulVec) : Allows B S w ↔ Allows U S w := by
  have hi : Function.Injective D.mulVec := by
    intro x y he
    apply hb
    rw [h,← mulVec_mulVec,← mulVec_mulVec,he]
  have ho := LinearMap.injective_iff_surjective.mp
    (show Function.Injective D.mulVecLin from hi)
  constructor
  · intro hp f c hs ha
    apply hp f c hs
    intro x
    rw [h,← mulVec_mulVec]
    exact ha (D *ᵥ x)
  intro hp f c hs ha
  apply hp f c hs
  intro x
  obtain ⟨y,hy⟩ := ho x
  change D *ᵥ y = x at hy
  rw [← hy,mulVec_mulVec,← h]
  exact ha y

theorem best_basis {B : Matrix ι (Fin r) ℝ} {D : Frame r r}
    {T : Finset (Finset ι)} (h : B = U * D)
    (hb : Function.Injective B.mulVec) (hw : Best B T w) : Best U T w :=
  ⟨fun S hs => (change_basis h hb).mp (hw.1 S hs),
    fun v hv => hw.2 v (fun S hs => (change_basis h hb).mpr (hv S hs))⟩

end RA18.Weight.Decoder
