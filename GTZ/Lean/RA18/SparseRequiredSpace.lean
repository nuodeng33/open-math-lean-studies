module

public import RA18.SparseUniversal
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exterior subspace of nonpositive gains determines one distinguished normal on the removed block. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

private theorem normal {B : Matrix ι (Fin m) ℝ}
    (hc : Fintype.card ι = m+1) (hi : Function.Injective B.mulVec) :
    ∃ u : ι → ℝ, sq u = 1 ∧ (∀ x, u ⬝ᵥ (B *ᵥ x) = 0) ∧ ∀ v, u ⬝ᵥ v = 0 → ∃ x, B *ᵥ x = v := by
  classical
  have hn : ¬ Function.Injective Bᵀ.mulVecLin := by
    intro h
    have hh := LinearMap.finrank_le_finrank_of_injective h
    rw [Module.finrank_pi,Module.finrank_pi,hc,Fintype.card_fin] at hh
    omega
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,h,he⟩ := hn
  let v := a-b
  have hv : Bᵀ *ᵥ v = 0 := by
    change Bᵀ *ᵥ a = Bᵀ *ᵥ b at h
    rw [show v = a-b from rfl,mulVec_sub,h,sub_self]
  have hp := (sq_nonnegative v).lt_of_ne (Ne.symm fun h =>
    (sub_ne_zero.mpr he) ((sq_zero_iff v).mp h))
  let u := (Real.sqrt (sq v))⁻¹ • v
  have hu : sq u = 1 := by
    rw [show u = _ • v from rfl,Index.euclid_smul,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  let f : (ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => u ⬝ᵥ x
      map_add' := fun _ _ => dotProduct_add _ _ _
      map_smul' := fun _ _ => dotProduct_smul _ _ _ }
  have hs : Function.Surjective f := by
    intro t
    exact ⟨t • u, show u ⬝ᵥ (t • u) = t by
      rw [dotProduct_smul,← sq_dot,hu,smul_eq_mul,mul_one]⟩
  have hl : LinearMap.range B.mulVecLin ≤ LinearMap.ker f := by
    rintro _ ⟨y,rfl⟩
    change u ⬝ᵥ (B *ᵥ y) = 0
    rw [show u = _ • v from rfl,smul_dotProduct,dotProduct_mulVec,← mulVec_transpose,
      hv,zero_dotProduct,smul_zero]
  have hr := f.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_self,Module.finrank_pi,hc] at hr
  have hz : Function.Injective B.mulVecLin := hi
  have hq := Submodule.eq_of_le_of_finrank_le hl (by
    rw [LinearMap.finrank_range_of_inj hz,Module.finrank_pi,Fintype.card_fin]
    omega)
  refine ⟨u,hu,fun x => hl (show B.mulVecLin x ∈ LinearMap.range B.mulVecLin from ⟨x,rfl⟩),fun y hy => ?_⟩
  have ht : y ∈ LinearMap.range B.mulVecLin := by rw [hq];exact hy
  exact ht

variable [DecidableEq ι] {U : Frame r m}

namespace Data
variable (Q : Data A w)
include Q

theorem nonpositive_inj (hu : Function.Injective U.mulVec)
    (hn : ∀ z, gap A w Iᶜ (U *ᵥ z) ≤ 0) :
    Function.Injective (left A w I * U).mulVec := by
  intro x y he
  have hf : left A w I *ᵥ (U *ᵥ (x-y)) = 0 := by
    rw [mulVec_mulVec,mulVec_sub,he,sub_self]
  have hg := hn (x-y)
  rw [Q.slack,hf,(sq_zero_iff _).mpr rfl,sub_zero] at hg
  apply sub_eq_zero.mp
  apply hu
  rw [mulVec_zero]
  exact Q.inject I _ hf ((sq_zero_iff _).mp (le_antisymm hg (sq_nonnegative _)))

theorem nonpositive_normal (hc : I.card = m+1) (hu : Function.Injective U.mulVec)
    (hn : ∀ z, gap A w Iᶜ (U *ᵥ z) ≤ 0) :
    ∃ u : I → ℝ, sq u = 1 ∧ (∀ x, u ⬝ᵥ (left A w I *ᵥ (U *ᵥ x)) = 0) ∧
      ∀ v, u ⬝ᵥ v = 0 → ∃ x, left A w I *ᵥ x = v ∧ sq (right A w I *ᵥ x) ≤ sq v := by
  obtain ⟨u,hs,he,h⟩ := normal ((Fintype.card_coe I).trans hc) (Q.nonpositive_inj hu hn)
  refine ⟨u,hs,fun x => by rw [mulVec_mulVec,he x],fun v hv => ?_⟩
  obtain ⟨z,hz⟩ := h v hv
  rw [← mulVec_mulVec] at hz
  have hh := hn z
  rw [Q.slack,hz] at hh
  exact ⟨_,hz,sub_nonpos.mp hh⟩

end Data

end RA18.Weight.Universal
