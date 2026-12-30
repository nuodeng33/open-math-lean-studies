import KSFinalFourForm

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


theorem pin_pair (x y : M) (hx : Q x = 1) (hy : Q y = 1) :
    ι Q x * ι Q y ∈ spinGroup Q := by
  obtain ⟨a,ha⟩ := letter_unit x (hx ▸ one_ne_zero : Q x ≠ 0)
  obtain ⟨b,hb⟩ := letter_unit y (hy ▸ one_ne_zero : Q y ≠ 0)
  have hxl : a ∈ lipschitzGroup Q := Subgroup.subset_closure (show a.val ∈ Set.range (ι Q)
    from ⟨x,ha.symm⟩)
  have hyl : b ∈ lipschitzGroup Q := Subgroup.subset_closure (show b.val ∈ Set.range (ι Q)
    from ⟨y,hb.symm⟩)
  refine ⟨⟨⟨a*b,(lipschitzGroup Q).mul_mem hxl hyl,?_⟩,?_⟩,
    ι_mul_ι_mem_evenOdd_zero Q x y⟩
  · change (a*b).val = _
    rw [Units.val_mul,ha,hb]
  · constructor
    · rw [star_mul,star_ι,star_ι,neg_mul_neg,mul_assoc,← mul_assoc (ι Q x),
        ι_sq_scalar,hx,map_one,one_mul,ι_sq_scalar,hy,map_one]
    · rw [star_mul,star_ι,star_ι,neg_mul_neg,mul_assoc,← mul_assoc (ι Q y),
        ι_sq_scalar,hy,map_one,one_mul,ι_sq_scalar,hx,map_one]

variable [Invertible (2:K)]

theorem pencil_unit (x y : M) (hx : Q x = 1) (hy : Q y = 1) (ho : Q.IsOrtho x y)
    (a b : K) (hab : a^2 + b^2 = 1) : Q (a • x + b • y) = 1 := by
  have h : Q.IsOrtho (a • x) (b • y) := by
    apply QuadraticMap.associated_isOrtho.mp
    rw [LinearMap.map_smul₂,map_smul,QuadraticMap.associated_isOrtho.mpr ho,
      smul_zero,smul_zero]
  rw [QuadraticMap.isOrtho_def.mp h,Q.map_smul,Q.map_smul,hx,hy,smul_eq_mul,smul_eq_mul,
    mul_one,mul_one]
  simpa only [pow_two] using hab

/-- The entire norm-one circle acts by left multiplication, including
    rotations other than the complex structure itself. -/
theorem spin_circle (x y : M) (hx : Q x = 1) (hy : Q y = 1) (ho : Q.IsOrtho x y)
    (a b : K) (hab : a^2 + b^2 = 1) :
    ∃ g : spinGroup Q, ∀ z : even Q,
      leftAction g z = a • z + b • (period Q x y 1 * z) := by
  refine ⟨⟨_,pin_pair x _ hx (pencil_unit x y hx hy ho a b hab)⟩,?_⟩
  intro z
  apply Subtype.ext
  rw [leftAction_apply]
  change ι Q x * ι Q (a • x + b • y) * z.val =
    a • z.val + b • (((1:K)⁻¹ • (ι Q x * ι Q y)) * z.val)
  rw [map_add,map_smul,map_smul,mul_add,mul_smul_comm,mul_smul_comm,ι_sq_scalar,hx,
    map_one,add_mul,smul_mul_assoc,smul_mul_assoc,one_mul,inv_one,one_smul]

end
end KSFinal
