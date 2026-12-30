import KSFinalDecode

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


variable [Invertible (2 : K)]

def evenPart (Q : QuadraticForm K M) : CliffordAlgebra Q →ₗ[K] even Q :=
  (⅟ (2:K) • (LinearMap.id + involute.toLinearMap : Module.End K (CliffordAlgebra Q))).codRestrict _
    (fun x => by
      apply involute_fixed_even
      change involute (⅟ (2:K) • (x + involute x)) = _
      rw [map_smul,map_add, involute_involute, add_comm]
      rfl)

theorem evenPart_val (Q : QuadraticForm K M) (x : CliffordAlgebra Q) :
    (evenPart Q x).val = ⅟ (2:K) • (x + involute x) := rfl

theorem evenPart_fixed (x : even Q) : evenPart Q x.val = x := by
  apply Subtype.ext
  rw [evenPart_val, involute_eq_of_mem_even x.property, ← two_smul K,
    smul_smul, invOf_mul_self, one_smul]

theorem evenPart_mul_left (x : even Q) (z : CliffordAlgebra Q) :
    evenPart Q (x.val * z) = x * evenPart Q z := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, evenPart_val, evenPart_val, map_mul, involute_eq_of_mem_even x.property,
    mul_smul_comm,mul_add]

theorem spinAlt_preimage (g : spinGroup Q) (a : ExteriorAlgebra K M) :
    (equivExterior Q).symm (spinAlt g a) = g.val * (equivExterior Q).symm a * (g⁻¹).val := by
  apply (equivExterior Q).injective
  rw [LinearEquiv.apply_symm_apply, ← spinAlt_image, LinearEquiv.apply_symm_apply]

namespace Frame
variable {n : ℕ} (B : Frame Q n)

def encode : (Finset (Fin n) → ExteriorAlgebra K M) →ₗ[K] Module.End K (even Q) :=
  LinearMap.mk₂ K
    (fun f x => evenPart Q (∑ s, (equivExterior Q).symm (f s) * x.val * B.tailWord s))
    (fun f h x => by
      simp only [Pi.add_apply,map_add,add_mul,Finset.sum_add_distrib])
    (fun c f x => by
      simp only [Pi.smul_apply,map_smul,smul_mul_assoc,← Finset.smul_sum])
    (fun f x y => by
      simp only [Subalgebra.coe_add,mul_add,add_mul,Finset.sum_add_distrib,map_add])
    (fun c f x => by
      simp only [Subalgebra.coe_smul,mul_smul_comm,smul_mul_assoc,← Finset.smul_sum,map_smul])

theorem encode_val (f : Finset (Fin n) → ExteriorAlgebra K M) (x : even Q) :
    B.encode f x = evenPart Q (∑ s, (equivExterior Q).symm (f s) * x.val * B.tailWord s) := rfl

theorem encode_decode (T : Module.End K (even Q)) : B.encode (B.decode T) = T := by
  apply LinearMap.ext
  intro x
  rw [encode_val]
  simp only [decode_val, LinearEquiv.symm_apply_apply, reconstruct,evenPart_fixed]

theorem encode_transport (g : spinGroup Q) (f : Finset (Fin n) → ExteriorAlgebra K M) :
    B.encode ((spinAlt g).compLeft _ f) = spinConj g (B.encode f) := by
  apply LinearMap.ext
  intro x
  change B.encode (fun s => spinAlt g (f s)) x =
    (⟨g.val,spinGroup.mem_even g.property⟩ : even Q) * (B.encode f (leftAction g⁻¹ x))
  rw [encode_val,encode_val, ← evenPart_mul_left, Finset.mul_sum]
  simp only [leftAction_apply,spinAlt_preimage,mul_assoc]

/-- A rational equivariant retraction onto the even regular endomorphisms.
    The right side contains only copies of the full exterior algebra. -/
theorem split_end :
    B.encode.comp B.decode = LinearMap.id ∧
    (∀ g : spinGroup Q, B.decode.comp (spinConj g) =
      ((spinAlt g).compLeft _).comp B.decode) ∧
    (∀ g : spinGroup Q, B.encode.comp ((spinAlt g).compLeft _) =
      (spinConj g).comp B.encode) := by
  exact ⟨LinearMap.ext B.encode_decode, fun g => LinearMap.ext (B.decode_transport g),
    fun g => LinearMap.ext (B.encode_transport g)⟩

end Frame
end
end KSFinal
