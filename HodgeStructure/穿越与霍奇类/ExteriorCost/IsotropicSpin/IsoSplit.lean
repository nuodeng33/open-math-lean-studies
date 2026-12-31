import IsoPair
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section

namespace IsotropicSpin

open Module

variable {K E U W : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E]
    [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    [AddCommGroup W] [Module K W]

def dimNull (A B : U →ₗ[K] W) :=
  finrank K (A.ker ⊓ B.ker : Submodule K U)

theorem split_pair (A B : E →ₗ[K] E) (P Q : U →ₗ[K] W) :
    dimNull (A.prodMap P) (B.prodMap Q) = dimNull A B + dimNull P Q := by
  unfold dimNull
  rw [LinearMap.ker_prodMap,LinearMap.ker_prodMap,Submodule.prod_inf_prod,
    (Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod]

theorem split_single (A : E →ₗ[K] E) (P : U →ₗ[K] W) :
    finrank K (A.prodMap P).ker = finrank K A.ker + finrank K P.ker := by
  rw [LinearMap.ker_prodMap,(Submodule.prodEquiv _ _).finrank_eq,Module.finrank_prod]

theorem lower {A D : E →ₗ[K] E} (P : U →ₗ[K] W)
    (he : finrank K E = 512) (ha : ∀ x, A (A x)=0)
    (hd : DualPair A D) :
    256 ≤ finrank K (A.prodMap P).ker := by
  have h := half ha hd
  rw [split_single]
  omega

theorem zero_pair {A B : E →ₗ[K] E} {z : K}
    (hn : z ≠ 0) (hp : ∀ y, A (B y)+B (A y)=z • y) :
    dimNull A B = 0 := by
  apply Submodule.finrank_eq_zero.mpr
  apply eq_bot_iff.mpr
  intro x hx
  exact transverse hn hp (LinearMap.mem_ker.mp hx.1) (LinearMap.mem_ker.mp hx.2)

theorem jump {A B D C G H : E →ₗ[K] E}
    {P Q R S : U →ₗ[K] W} {z : K}
    (he : finrank K E = 512)
    (ha : ∀ x, A (A x)=0) (hb : ∀ x, B (B x)=0)
    (hd : DualPair A D) (hc : DualPair B C)
    (hu : Oppose A B) (hv : Oppose A C)
    (hn : z ≠ 0) (hp : ∀ y, G (H y)+H (G y)=z • y)
    (h : dimNull R S ≤ dimNull P Q) :
    dimNull (G.prodMap R) (H.prodMap S) + 128 ≤
    dimNull (A.prodMap P) (B.prodMap Q) := by
  have h4 : 4 * dimNull A B = finrank K E := quarter ha hb hd hc hu hv
  rw [split_pair,split_pair,zero_pair hn hp]
  omega

end IsotropicSpin
