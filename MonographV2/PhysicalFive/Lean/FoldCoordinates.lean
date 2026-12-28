import StructureCompetition.Transition45.Transition
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Coordinates adapted to a normalized kernel direction. -/
namespace MF25.RayJet
open StructureCompetition.Transition45 Filter Topology Set
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 5600

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem adapted_coordinates {k : X} {σ : X →L[ℝ] ℝ}
    (dim : Module.finrank ℝ X = 39) (sk : σ k = 1) :
    ∃ A : X ≃L[ℝ] Track × ℝ, A k = (0,1) ∧ ∀ x, (A x).2 = σ x := by
  let K := LinearMap.ker σ.toLinearMap
  let r : X → K := fun x => ⟨x - σ x • k, by
    change σ (x - σ x • k) = 0
    rw [map_sub,map_smul,sk,smul_eq_mul,mul_one,sub_self]⟩
  let e : X ≃ₗ[ℝ] K × ℝ := {
    toFun := fun x => (r x, σ x)
    invFun := fun y => y.1.val + y.2 • k
    left_inv := by intro x; exact sub_add_cancel x _
    right_inv := by
      rintro ⟨x,t⟩
      have h : σ (x.val + t • k) = t := by
        have hx : σ x.val = 0 := x.property
        rw [map_add,map_smul,hx,sk,smul_eq_mul,mul_one,zero_add]
      refine Prod.ext (Subtype.ext ?_) h
      change x.val + t • k - σ (x.val + t • k) • k = x.val
      rw [h,add_sub_cancel_right]
    map_add' := by
      intro x y
      refine Prod.ext (Subtype.ext ?_) (map_add σ x y)
      change x+y - σ (x+y) • k = (x - σ x • k) + (y - σ y • k)
      rw [map_add,add_smul]
      abel
    map_smul' := by
      intro c x
      refine Prod.ext (Subtype.ext ?_) (map_smul σ c x)
      change c • x - σ (c • x) • k = c • (x - σ x • k)
      rw [map_smul,smul_eq_mul,mul_smul,smul_sub] }
  have hd : Module.finrank ℝ K = Module.finrank ℝ Track := by
    have h := e.finrank_eq
    rw [dim,Module.finrank_prod,Module.finrank_self] at h
    simp only [Track,Module.finrank_pi,Fintype.card_fin]
    omega
  obtain ⟨E⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq hd
  let A := (e.trans (E.prodCongr (LinearEquiv.refl ℝ ℝ))).toContinuousLinearEquiv
  refine ⟨A,?_,fun x => rfl⟩
  have hk : r k = 0 := by
    apply Subtype.ext
    change k - σ k • k = 0
    rw [sk,one_smul,sub_self]
  change (E (r k),σ k) = _
  rw [hk,map_zero,sk]

theorem inverse_equiv {A : X →L[ℝ] Y} {J : Y →L[ℝ] X}
    (dim : Module.finrank ℝ X = Module.finrank ℝ Y)
    (h : Function.LeftInverse J A) :
    ∃ e : X ≃L[ℝ] Y, e.toContinuousLinearMap = A ∧ ∀ y, e.symm y = J y := by
  let e := (LinearMap.linearEquivOfInjective A.toLinearMap h.injective dim).toContinuousLinearEquiv
  refine ⟨e,rfl,fun y => ?_⟩
  have hy : A (e.symm y) = y := e.apply_symm_apply y
  exact (h (e.symm y)).symm.trans (congrArg J hy)

#print axioms adapted_coordinates
#print axioms inverse_equiv
end
end MF25.RayJet
