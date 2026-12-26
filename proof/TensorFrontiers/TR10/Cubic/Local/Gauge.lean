module

public import TensorFrontiers.TR10.Cubic.Local.Run
public import TensorFrontiers.TR10.Cubic.Local.Pivot
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Quotient.Basic

/-! Fixed complementary coordinates persist over any split place. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Topology Matrix
open scoped Classical

namespace TensorFrontiers.TR10.Cubic.Local


open scoped Matrix

theorem generalized {X Y : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] (f : X →ₗ[ℂ] Y) :
    ∃ L : Y →ₗ[ℂ] X, (∀ x, f (L (f x)) = f x) ∧ ∀ y, L (f (L y)) = L y := by
  obtain ⟨a,ha⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (by
      rintro ⟨y,x,rfl⟩
      exact ⟨x,rfl⟩))
  obtain ⟨b,hb⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.subtype_injective _))
  have hA (w : LinearMap.range f) : f (a w) = w.val :=
    congrArg Subtype.val (DFunLike.congr_fun ha w)
  have hB (w : LinearMap.range f) : b w.val = w := DFunLike.congr_fun hb w
  refine ⟨a.comp b,fun x => ?_,fun y => ?_⟩
  · change f (a (b (f.rangeRestrict x).val)) = _
    rw [hB,hA]
    rfl
  simp only [LinearMap.comp_apply,hA,hB]

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem choose_gauge (M : Matrix κ ι ℂ) (a : κ → ℂ) :
    ∃ L : Matrix ι κ ℂ, L * M * L = L ∧
      ∀ (y : κ → ℂ) (b : ℂ) (x : ι → ℂ), y = b • a + M *ᵥ x → L *ᵥ y = 0 →
        ∃ t : ℂ, y = t • a := by
  let S := Submodule.span ℂ ({a} : Set (κ → ℂ))
  let f := S.mkQ.comp M.mulVecLin
  obtain ⟨B,h₁,h₂⟩ := generalized f
  let L := Matrix.toLin'.symm (B.comp S.mkQ)
  have hL (y) : L *ᵥ y = B (S.mkQ y) := by
    change Matrix.toLin' L y = _
    simp [L]
  refine ⟨L,?_,?_⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    change (L * M * L) *ᵥ y = L *ᵥ y
    rw [← mulVec_mulVec,← mulVec_mulVec,hL,hL]
    exact h₂ _
  intro y b x hy h
  have ha : S.mkQ a = 0 := Submodule.Quotient.mk_eq_zero S |>.mpr
    (Submodule.subset_span (Set.mem_singleton _))
  have he : S.mkQ y = f x := by rw [hy,map_add,map_smul,ha,smul_zero,zero_add]; rfl
  rw [hL,he] at h
  have hz : S.mkQ y = 0 := by rw [he,← h₁ x,h,map_zero]
  obtain ⟨t,ht⟩ := Submodule.mem_span_singleton.mp ((Submodule.Quotient.mk_eq_zero S).mp hz)
  exact ⟨t,ht.symm⟩

variable {R : Type} [CommRing R] (σ : Place R)

omit [Fintype ι] in
theorem res_mulVec (M : Matrix ι κ R) (x : κ → R) :
    σ.res ∘ (M *ᵥ x) = M.map σ.res *ᵥ (σ.res ∘ x) :=
  funext (σ.res.map_mulVec _ _)

omit [Fintype ι] [Fintype κ] in
theorem lift_matrix (M : Matrix ι κ ℂ) : (M.map σ.lift).map σ.res = M := by
  ext
  simp

/-- The coefficients of a complementary projection stay infinitesimal
when the data vanish under its reduction. -/
theorem project (P : Matrix κ ι R) (L : Matrix ι κ ℂ)
    (hL : L * P.map σ.res * L = L) (v : κ → R) (hv : L *ᵥ (σ.res ∘ v) = 0) :
    ∃ x : ι → R, σ.res ∘ x = 0 ∧ L.map σ.lift *ᵥ (v - P *ᵥ x) = 0 := by
  let A := L.map σ.lift
  let M := (P.map σ.res).map σ.lift
  let D := 1 + A * (P - M)
  have hi : D.map σ.res = 1 := by
    unfold D
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul,
      Matrix.map_sub _ (map_sub _), Matrix.map_one _ (map_zero _) (map_one _)]
    rw [show M.map σ.res = P.map σ.res from lift_matrix _ _,sub_self,Matrix.mul_zero,add_zero]
  have hu : IsUnit D.det := σ.unit (by
    rw [RingHom.map_det,RingHom.mapMatrix_apply,hi,det_one]
    exact one_ne_zero)
  let x := D⁻¹ *ᵥ (A *ᵥ v)
  have he : D *ᵥ x = A *ᵥ v := by
    unfold x
    rw [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec]
  have hA : A * M * A = A := by
    simpa only [Matrix.map_mul] using congrArg (fun B => B.map σ.lift) hL

  refine ⟨x,?_,?_⟩
  · have ht := congrArg (fun z => σ.res ∘ z) he
    change σ.res ∘ (D *ᵥ x) = σ.res ∘ (A *ᵥ v) at ht
    rwa [res_mulVec σ D x,res_mulVec σ A v,hi,one_mulVec,show A.map σ.res = L from lift_matrix _ _,hv] at ht
  have hh : (A * M) * D = A * P := by
    rw [show D = 1 + A * (P - M) from rfl,mul_add,mul_one,← Matrix.mul_assoc,hA,Matrix.mul_sub]
    abel
  have ht := congrArg (Matrix.mulVec (A * M)) he
  change A *ᵥ (v - P *ᵥ x) = 0
  rw [mulVec_mulVec x (A*M) D,mulVec_mulVec v (A*M) A,hA,hh] at ht
  rw [mulVec_sub,mulVec_mulVec x A P,ht,sub_self]

end TensorFrontiers.TR10.Cubic.Local
