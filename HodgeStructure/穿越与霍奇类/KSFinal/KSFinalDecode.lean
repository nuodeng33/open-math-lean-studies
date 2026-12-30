import KSFinalAssemble

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


/-- The conjugation action for the *left regular* spin representation. -/
def spinConj (g : spinGroup Q) : Module.End K (Module.End K (even Q)) :=
  (LinearMap.compRight K (leftAction g)).comp (LinearMap.lcomp K (even Q) (leftAction g⁻¹))

theorem spinConj_val (g : spinGroup Q) (T : Module.End K (even Q)) (x : even Q) :
    (spinConj g T x).val = g.val * (T (leftAction g⁻¹ x)).val := rfl

variable [Invertible (2 : K)]

def spinAlt (g : spinGroup Q) : Module.End K (ExteriorAlgebra K M) :=
  (ExteriorAlgebra.map (spinAction g).toLinearMap).toLinearMap

theorem spinAlt_image (g : spinGroup Q) (x : CliffordAlgebra Q) :
    spinAlt g (equivExterior Q x) = equivExterior Q (g.val * x * (g⁻¹).val) := by
  rw [← map_spinAction, exterior_natural]
  rfl

namespace Frame
variable {n : ℕ} (B : Frame Q n)

theorem coeff_unique {T : Module.End K (even Q)} {a : Finset (Fin n) → CliffordAlgebra Q}
    (h : ∀ x : even Q, (∑ s, a s * x.val * B.tailWord s) = (T x).val) :
    ∀ s, B.coeff s T = a s := by
  have hz : ∀ x : even Q, (∑ s, (B.coeff s T - a s) * x.val * B.tailWord s) = 0 := by
    intro x
    simp only [sub_mul, Finset.sum_sub_distrib, h, reconstruct, sub_self]
  exact fun s => sub_eq_zero.mp (B.separate hz s)

theorem coeff_transport (g : spinGroup Q) (T : Module.End K (even Q)) :
    ∀ s, B.coeff s (spinConj g T) = g.val * B.coeff s T * (g⁻¹).val := by
  apply B.coeff_unique (a := fun s => g.val * B.coeff s T * (g⁻¹).val)
  intro x
  rw [spinConj_val, ← B.reconstruct T (leftAction g⁻¹ x), Finset.mul_sum]
  simp only [leftAction_apply, mul_assoc]

def decode : Module.End K (even Q) →ₗ[K] (Finset (Fin n) → ExteriorAlgebra K M) :=
  LinearMap.pi fun s => (equivExterior Q).toLinearMap.comp (B.coeff s)

theorem decode_val (T : Module.End K (even Q)) (s : Finset (Fin n)) :
    B.decode T s = equivExterior Q (B.coeff s T) := rfl

theorem decode_transport (g : spinGroup Q) (T : Module.End K (even Q)) :
    B.decode (spinConj g T) = (spinAlt g).compLeft _ (B.decode T) := by
  funext s
  change B.decode (spinConj g T) s = spinAlt g (B.decode T s)
  rw [decode_val, decode_val, coeff_transport, spinAlt_image]

theorem decode_injective : Function.Injective B.decode := by
  intro T T' h
  have hc (s) : B.coeff s T = B.coeff s T' :=
    (equivExterior Q).injective (congrFun h s)
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  rw [← B.reconstruct T x, ← B.reconstruct T' x]
  simp only [hc]

theorem fixed_iff (H : Set (spinGroup Q)) (T : Module.End K (even Q)) :
    (∀ g ∈ H, spinConj g T = T) ↔
      (∀ s, ∀ g ∈ H, spinAlt g (B.decode T s) = B.decode T s) := by
  constructor
  · intro h s g hg
    exact congrFun ((B.decode_transport g T).symm.trans (congrArg B.decode (h g hg))) s
  · intro h g hg
    apply B.decode_injective
    rw [B.decode_transport]
    exact funext fun s => h s g hg

end Frame
end
end KSFinal
