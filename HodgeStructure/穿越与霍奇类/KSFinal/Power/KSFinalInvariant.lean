import KSFinalInverse

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


variable [Invertible (2:K)]

theorem spin_inv (g : spinGroup Q) (v : M) : spinAction g (spinAction g⁻¹ v) = v := by
  apply injective_ι Q
  change ι Q (rho g (rho g⁻¹ v)) = _
  rw [rho_ι,rho_ι,inv_inv]
  simp only [mul_assoc]
  rw [← mul_assoc g.val, show g.val * (g⁻¹).val = 1 from spinGroup.coe_mul_star_self g,
    one_mul,mul_one]

theorem spin_onto (g : spinGroup Q) : Function.Surjective (spinAction g) :=
  fun v => ⟨_,spin_inv g v⟩

theorem act_spin (g : spinGroup Q) (u v : M) (x : even Q) :
    act Q u (spinAction g v) (leftAction g x) = leftAction g (act Q u v x) := by
  apply Subtype.ext
  rw [act_val,leftAction_apply,leftAction_apply,act_val]
  change ι Q (rho g v) * _ * _ = _
  rw [rho_ι]
  simp only [mul_assoc]
  rw [← mul_assoc (g⁻¹).val, show (g⁻¹).val * g.val = 1 from spinGroup.coe_star_mul_self g,one_mul]

def coefficient (h : even Q) (u : M) (x y : even Q) : M →ₗ[K] K :=
  (pairing h x).comp
    (({toFun := fun f => f y, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl} : Module.End K (even Q) →ₗ[K] even Q).comp (act Q u))

theorem coefficient_val (h : even Q) (u : M) (x y : even Q) (v : M) :
    coefficient h u x y v = pairing h x (act Q u v y) := rfl

theorem coefficient_natural (g : spinGroup Q) (h : even Q) (u : M) (x y : even Q) :
    coefficient h u (leftAction g x) (leftAction g y) =
    (coefficient h u x y).comp (spinAction g⁻¹).toLinearMap := by
  apply LinearMap.ext
  intro v
  change pairing h (leftAction g x) (act Q u v (leftAction g y)) =
    pairing h x (act Q u (spinAction g⁻¹ v) y)
  have hv := act_spin g u (spinAction g⁻¹ v) y
  rw [spin_inv] at hv
  rw [hv,pairing_spin]

namespace Frame
variable {n : ℕ} (B : Frame Q n)

def contracted (h : even Q) (u : M) (x y z t : even Q) : K :=
  B.inverse (Q u) (coefficient h u x y) (coefficient h u z t)

def fourForm (h : even Q) (u : M) (x y z t : even Q) : K :=
  B.contracted h u x y z t - B.contracted h u x z y t + B.contracted h u x t y z

theorem contracted_invariant (g : spinGroup Q) (h : even Q) (u : M)
    (x y z t : even Q) :
    B.contracted h u (leftAction g x) (leftAction g y) (leftAction g z) (leftAction g t) =
    B.contracted h u x y z t := by
  rw [contracted,contracted,coefficient_natural,coefficient_natural]
  exact B.inverse_natural _ (spin_onto g⁻¹) _ _ _

theorem four_invariant (g : spinGroup Q) (h : even Q) (u : M) (x y z t : even Q) :
    B.fourForm h u (leftAction g x) (leftAction g y) (leftAction g z) (leftAction g t) =
    B.fourForm h u x y z t := by
  simp only [fourForm, B.contracted_invariant]

theorem four_independent (D : Frame Q n) (h : even Q) (u : M) (x y z t : even Q) :
    B.fourForm h u x y z t = D.fourForm h u x y z t := by
  simp only [fourForm, contracted, inverse, B.sharp_invariant D]

end Frame
end
end KSFinal
