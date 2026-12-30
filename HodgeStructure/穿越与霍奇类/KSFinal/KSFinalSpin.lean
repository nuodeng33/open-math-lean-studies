import KSFinalParity

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


variable [Invertible (2 : K)]

theorem conjugate_in (g : spinGroup Q) (x : M) :
    ∃ y : M, ι Q y = g.val * ι Q x * (g⁻¹).val := by
  have h := spinGroup.conjAct_smul_ι_mem_range_ι
    (x := spinGroup.toUnits g) (show (spinGroup.toUnits g).val ∈ spinGroup Q from g.property) x
  exact LinearMap.mem_range.mp h

def rho (g : spinGroup Q) (v : M) : M := (conjugate_in g v).choose

theorem rho_ι (g : spinGroup Q) (x : M) :
    ι Q (rho g x) = g.val * ι Q x * (g⁻¹).val := (conjugate_in g x).choose_spec

omit [Invertible (2 : K)] in
theorem reduce_conj (g : spinGroup Q) (x y : CliffordAlgebra Q) :
    g.val * x * (g⁻¹).val * (g.val * y * (g⁻¹).val) =
    g.val * (x * y) * (g⁻¹).val := by
  have u : (g⁻¹).val * g.val = 1 := spinGroup.coe_star_mul_self g
  simp only [mul_assoc]
  rw [← mul_assoc (g⁻¹).val, u, one_mul]

theorem rho_norm (g : spinGroup Q) (v : M) : Q (rho g v) = Q v := by
  apply FaithfulSMul.algebraMap_injective K (CliffordAlgebra Q)
  rw [← ι_sq_scalar, rho_ι, reduce_conj, ι_sq_scalar, ← Algebra.commutes (Q v) g.val,
    mul_assoc, show g.val * (g⁻¹).val = 1 from spinGroup.coe_mul_star_self g, mul_one]

def spinAction (g : spinGroup Q) : Q →qᵢ Q where
  toFun := rho g
  map_add' u v := by
    apply injective_ι Q
    rw [rho_ι, map_add, mul_add, add_mul, map_add, rho_ι, rho_ι]
  map_smul' c v := by
    apply injective_ι Q
    rw [rho_ι,map_smul,mul_smul_comm,smul_mul_assoc]
    change c • _ = ι Q (c • rho g v)
    rw [map_smul, rho_ι]
  map_app' := rho_norm g

theorem map_spinAction (g : spinGroup Q) (z : CliffordAlgebra Q) :
    CliffordAlgebra.map (spinAction g) z = g.val * z * (g⁻¹).val := by
  induction z using CliffordAlgebra.left_induction with
  | algebraMap c =>
    rw [AlgHom.commutes, ← Algebra.commutes c g.val, mul_assoc,
      show g.val * (g⁻¹).val = 1 from spinGroup.coe_mul_star_self g, mul_one]
  | add a b ha hb => rw [map_add, ha, hb, mul_add, add_mul]
  | ι_mul x m hx =>
    rw [map_mul, map_apply_ι, hx]
    change ι Q (rho g m) * _ = _
    rw [rho_ι, reduce_conj]

theorem alt_spinAction (g : spinGroup Q) (j : ℕ) (a : ⋀[K]^j M) :
    embedAlt Q j (exteriorPower.map j (spinAction g).toLinearMap a) =
      g.val * (embedAlt Q j a) * (g⁻¹).val := by
  rw [← map_spinAction]
  apply (equivExterior Q).injective
  rw [exterior_natural]
  change equivExterior Q ((equivExterior Q).symm
    (exteriorPower.map j (spinAction g).toLinearMap a).val) =
      ExteriorAlgebra.map _ (equivExterior Q ((equivExterior Q).symm a.val))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, exteriorPower.coe_map]

end
end KSFinal
