import ParitySameNearQuadratic
import Mathlib.LinearAlgebra.Projection

/-! Split the actual cubic into its simple real-root block and the invariant
quadratic block by an explicit algebraic projection. This does not assume
semisimplicity of the quadratic factor. -/
noncomputable section
namespace MAIS.Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option maxRecDepth 4096

def quadEnd (A : E →L[ℝ] E) (s d : ℝ) := A^2-s • A+d • 1

theorem quadEnd_apply (A : E →L[ℝ] E) (s d : ℝ) (v : E) :
    quadEnd A s d v = A (A v)-s • A v+d • v := by
  simp [quadEnd,pow_two,ContinuousLinearMap.mul_apply]

theorem quadEnd_commute (A : E →L[ℝ] E) (s d : ℝ) (v : E) :
    quadEnd A s d (A v) = A (quadEnd A s d v) := by
  simp only [quadEnd_apply,map_add,map_sub,map_smul]

theorem quadEnd_on_eigen (A : E →L[ℝ] E) {s d r : ℝ} {v : E} (h : A v=r • v) :
    quadEnd A s d v = (r^2-s*r+d) • v := by
  rw [quadEnd_apply,h,map_smul,h,smul_smul,smul_smul,←sub_smul,←add_smul,pow_two]

structure CubicSplit (A : E →L[ℝ] E) (r s d : ℝ) where
  left : Submodule ℝ E
  right : Submodule ℝ E
  equiv : (left × right) ≃L[ℝ] E
  block : left →L[ℝ] left
  quad : ∀ x, block (block x)=s • block x-d • x
  spec : ∀ (x : left × right), A (equiv x)=equiv (block x.1,r • x.2)
  hasRight : ∃ x : right, x ≠ 0

def cubicSplit {A : E →L[ℝ] E} {r s d : ℝ} (hk : r^2-s*r+d ≠ 0)
    (hEq : ∀ v, A (quadEnd A s d v)=r • quadEnd A s d v)
    (hR : ∃ v : E, v ≠ 0 ∧ A v=r • v) : CubicSplit A r s d := by
  let Q := quadEnd A s d
  let c := r^2-s*r+d
  let P : E →ₗ[ℝ] E := c⁻¹ • Q.toLinearMap
  have hc : c ≠ 0 := hk
  have hPa (v : E) : P (A v)=A (P v) := by
    change c⁻¹ • Q (A v)=A (c⁻¹ • Q v)
    rw [quadEnd_commute,map_smul]
  have hAp (v : E) : A (P v)=r • P v := by
    change A (c⁻¹ • Q v)=r • (c⁻¹ • Q v)
    rw [map_smul,hEq,smul_smul,smul_smul,mul_comm r]
  have hre (v : E) (hv : A v=r • v) : P v=v := by
    change c⁻¹ • Q v=v
    rw [quadEnd_on_eigen A hv,smul_smul,inv_mul_cancel₀ hc,one_smul]
  have hi (v : E) : P (P v)=P v := hre _ (hAp v)
  let L := LinearMap.ker P
  let R := LinearMap.range P
  have hC : IsCompl L R := by
    constructor
    · apply Submodule.disjoint_def.mpr
      intro u hu ⟨x,hx⟩
      have h0 : P u=0 := hu
      rw [←hx,hi] at h0
      exact hx.symm.trans h0
    · apply codisjoint_iff_le_sup.mpr
      intro u _
      have hl : u-P u ∈ L := by
        change P (u-P u)=0
        rw [map_sub,hi,sub_self]
      have hr : P u ∈ R := ⟨u,rfl⟩
      simpa only [sub_add_cancel] using Submodule.add_mem_sup hl hr
  have hAL (u : L) : A u.1 ∈ L := by
    change P (A u.1)=0
    rw [hPa,show P u.1=0 from u.2,map_zero]
  let AL : L →ₗ[ℝ] L := ((A.toLinearMap.comp L.subtype).codRestrict L hAL)
  refine ⟨L,R,(L.prodEquivOfIsCompl R hC).toContinuousLinearEquiv,
    AL.toContinuousLinearMap,?_,?_,?_⟩
  · intro u
    apply Subtype.ext
    change A (A u.1)=s • A u.1-d • u.1
    have hp0 : P u.1=0 := u.2
    have hq0 : Q u.1=0 := by
      change c⁻¹ • Q u.1=0 at hp0
      exact (smul_eq_zero.mp hp0).resolve_left (inv_ne_zero hc)
    rw [quadEnd_apply] at hq0
    have hh := (eq_neg_of_add_eq_zero_left hq0 : A (A u.1)-s • A u.1 = -(d • u.1))
    rw [sub_eq_iff_eq_add] at hh
    rw [hh]
    abel
  · rintro ⟨u,w⟩
    change A (u.1+w.1) = A u.1+(r • w.1)
    obtain ⟨x,hx⟩ := w.2
    rw [map_add,←hx,hAp]
  · obtain ⟨v,hv,hAv⟩ := hR
    let w : R := ⟨v,⟨v,hre _ hAv⟩⟩
    refine ⟨w,fun hh => ?_⟩
    exact hv (congrArg Subtype.val hh)

#print axioms cubicSplit
end MAIS.Cone
