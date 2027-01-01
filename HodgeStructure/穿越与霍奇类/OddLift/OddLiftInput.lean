import OddLiftMap

namespace OddLift

open Matrix Module TensorProduct

variable {L S ι : Type*} [Field L] [CommRing S] [Algebra L S] [Fintype ι] [DecidableEq ι]

omit [Algebra L S] in
theorem lift_vec (φ : L →+* S) {a : L} {v : ι → L} {A : Matrix ι ι L}
    (h : A *ᵥ v = a • v) : (φ.mapMatrix A) *ᵥ (φ ∘ v) = φ a • (φ ∘ v) := by
  funext i
  change (A.map φ *ᵥ (φ ∘ v)) i = φ a * φ (v i)
  rw [← φ.map_mulVec, h,Pi.smul_apply,smul_eq_mul,map_mul]

theorem test {x y : S} (h : ∀ f : S →ₗ[L] L, f x = f y) : x = y := by
  apply (Module.Free.chooseBasis L S).eval_injective
  exact LinearMap.ext h

end OddLift
