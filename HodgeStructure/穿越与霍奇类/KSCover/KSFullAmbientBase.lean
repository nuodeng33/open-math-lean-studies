import KSFullAmbientRetract

namespace KSAmbient
open KSLocal KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open TensorProduct
variable {R S M N P Q : Type*} [CommRing R] [CommRing S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
variable [Algebra R S]

namespace Step

def extend (S : Type*) [CommRing S] [Algebra R S] (A : Step R M N) :
    Step S (S ⊗[R] M) (S ⊗[R] N) :=
  ⟨A.d.baseChange S,A.e.baseChange S,A.a.baseChange S⟩

theorem square (d : Module.End R M) (h : ∀ x, d (d x) = 0)
    (x : S ⊗[R] M) : d.baseChange S (d.baseChange S x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | tmul t x => simp [h]
  | add x y a b => rw [map_add,map_add,a,b,add_zero]

theorem extendChain (S : Type*) [CommRing S] [Algebra R S] (A : Step R M N)
    (h : A.chain) : (extend S A).chain :=
  ⟨square _ h.1,square _ h.2⟩

theorem extendClosed (S : Type*) [CommRing S] [Algebra R S] (A : Step R M N)
    (h : A.closed) : (extend S A).closed := by
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul t x =>
    have e := h x
    simp only [extend,LinearMap.baseChange_tmul,←tmul_add,e,tmul_zero]
  | add x y a b =>
    rw [map_add,map_add,map_add,map_add,add_add_add_comm,a,b,zero_add]

variable (ρ : S →ₐ[R] R)

def back : S ⊗[R] N →ₗ[R] N :=
  (TensorProduct.lid R N).toLinearMap.comp (ρ.toLinearMap.rTensor N)

theorem backValue (t : S) (y : N) : back ρ (t ⊗ₜ[R] y) = ρ t • y := rfl

theorem backAction (c : S) (y : S ⊗[R] N) : back ρ (c • y) = ρ c • back ρ y := by
  induction y using TensorProduct.inductionOn with
  | tmul t y =>
      rw [smul_tmul',backValue,backValue,smul_eq_mul,map_mul,mul_smul]
  | add x y a b => rw [smul_add,map_add,a,b,map_add,smul_add]

theorem backCommute (e : Module.End R N) (y : S ⊗[R] N) :
    back ρ (e.baseChange S y) = e (back ρ y) := by
  induction y using TensorProduct.inductionOn with
  | tmul t y => rw [LinearMap.baseChange_tmul,backValue,backValue,map_smul]
  | add x y a b => rw [map_add,map_add,a,b,map_add,map_add]

theorem testBase (A : Step R M N) : tests ρ A (extend S A) := by
  refine ⟨TensorProduct.mk R S M 1,back ρ,fun _ => rfl,backCommute ρ _,?_,backAction ρ⟩
  intro x
  change back ρ ((1:S) ⊗ₜ[R] A.a x) = _
  rw [backValue,map_one,one_smul]

end Step

end
end KSAmbient