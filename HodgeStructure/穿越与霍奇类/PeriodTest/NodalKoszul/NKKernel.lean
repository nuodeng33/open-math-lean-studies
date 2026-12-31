import NKTransfer
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms

namespace NodalKoszul
open scoped TensorProduct
variable {K R V : Type*} [Field K] [CommRing R] [Algebra K R]
  [AddCommGroup V] [Module K V]
variable {E U B Z L : Submodule K R}

def product (E B : Submodule K R) : (E ⊗[K] B) →ₗ[K] R :=
  TensorProduct.lift ((LinearMap.mul K R).compl₁₂ E.subtype B.subtype)

theorem product_tmul (e : E) (b : B) :
    product E B (e ⊗ₜ[K] b) = (e : R) * (b : R) := by
  rw [product, TensorProduct.lift.tmul]
  rfl

def coeff (dom : E * Z ≤ B) (e : E) (z : Z) : B :=
  ⟨(e : R) * (z : R), dom (Submodule.mul_mem_mul e.2 z.2)⟩

def relations (dom : E * Z ≤ B) : Submodule K (E ⊗[K] B) :=
  Submodule.span K {x | ∃ (e e' : E) (z : Z),
    x = e ⊗ₜ[K] (coeff dom e' z) - e' ⊗ₜ[K] (coeff dom e z)}

def ExactRows (E B Z : Submodule K R) : Prop :=
  ∃ dom : E * Z ≤ B, (product E B).ker = relations dom

theorem rel_le (dom : E * Z ≤ B) : relations dom ≤ (product E B).ker := by
  apply Submodule.span_le.mpr
  rintro a ⟨e,e',z,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [map_sub,product_tmul,product_tmul,sub_eq_zero]
  exact mul_left_comm (e : R) (e' : R) (z : R)

theorem factor_linear {M : Type*} [AddCommGroup M] [Module K M]
    (m : M →ₗ[K] R) (g : M →ₗ[K] V) (hg : m.ker ≤ g.ker) :
    ∃ l : R →ₗ[K] V, ∀ t : M, l (m t) = g t := by
  let l := (m.ker.liftQ g hg).comp m.quotKerEquivRange.symm.toLinearMap
  obtain ⟨l',hl'⟩ := l.exists_extend
  refine ⟨l',?_⟩
  intro t
  have ht : m t ∈ m.range := ⟨t,rfl⟩
  refine (LinearMap.congr_fun hl' ⟨m t,ht⟩).trans ?_
  change m.ker.liftQ g hg (m.quotKerEquivRange.symm ⟨m t,ht⟩) = g t
  rw [LinearMap.quotKerEquivRange_symm_apply_image,Submodule.mkQ_apply,
    Submodule.liftQ_apply]

set_option backward.isDefEq.respectTransparency false in
theorem descends_of_exact (h : ExactRows E B Z) : Descends E B Z V := by
  obtain ⟨dom,he⟩ := h
  intro f hf
  let g : (E ⊗[K] B) →ₗ[K] V := TensorProduct.lift (f.compl₂ B.subtype)
  have hg : (product E B).ker ≤ g.ker := by
    rw [he]
    apply Submodule.span_le.mpr
    rintro a ⟨e,e',z,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub,sub_eq_zero]
    unfold g
    rw [TensorProduct.lift.tmul, TensorProduct.lift.tmul]
    exact hf e e' (z : R) z.2
  obtain ⟨l',hl⟩ := factor_linear (M := E ⊗[K] B) (product E B) g hg
  refine ⟨l',?_⟩
  intro e b hb
  have ha := hl (e ⊗ₜ[K] (⟨b,hb⟩ : B))
  unfold g at ha
  rw [product_tmul, TensorProduct.lift.tmul] at ha
  exact ha

set_option backward.isDefEq.respectTransparency false in
theorem exact_of_descends (dom : E * Z ≤ B) (h : Descends E B Z K) :
    ExactRows E B Z := by
  refine ⟨dom,le_antisymm ?_ (rel_le dom)⟩
  intro x hx
  by_contra hn
  obtain ⟨l,hl,hl'⟩ := Submodule.exists_le_ker_of_notMem
    (K := K) (V := E ⊗[K] B) (p := relations dom) hn
  obtain ⟨pr,hpr⟩ := LinearMap.exists_extend (LinearMap.id (M := B) (R := K))
  have hp (b : B) : pr (b:R) = b := LinearMap.congr_fun hpr b
  let f := ((TensorProduct.mk K E B).compl₂ pr).compr₂ l
  have hf : Symmetric E Z f := by
    intro e e' z hz
    let t : Z := ⟨z,hz⟩
    change l (e ⊗ₜ[K] pr (coeff dom e' t : R)) =
      l (e' ⊗ₜ[K] pr (coeff dom e t : R))
    rw [hp,hp,← sub_eq_zero,← map_sub]
    apply LinearMap.mem_ker.mp
    apply hl'
    exact Submodule.subset_span ⟨e,e',t,rfl⟩
  obtain ⟨g,hg⟩ := h f hf
  have hq : l = g.comp (product E B) := by
    apply TensorProduct.ext'
    intro e b
    rw [LinearMap.comp_apply,product_tmul,hg e (b : R) b.2]
    change _ = l (e ⊗ₜ[K] pr (b : R))
    rw [hp]
  apply hl
  rw [hq,LinearMap.comp_apply,LinearMap.mem_ker.mp hx,map_zero]

theorem exact_transfer (inside : U * L ≤ Z) (dom : (E * U) * Z ≤ B)
    (high : ExactRows U B (E * (U * L)))
    (low : ExactRows E (U * B) (U * (U * Z))) :
    ExactRows (E * U) B Z :=
  exact_of_descends dom (transfer inside dom
    (descends_of_exact high) (descends_of_exact low))

end NodalKoszul