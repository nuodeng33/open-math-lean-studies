import KSFinalExterior

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


/-- Rescale an even Clifford algebra. The generator is a pair of vectors. -/
def scaleEven (Q D : QuadraticForm K M) (c : K)
    (h : ∀ v, Q v = c * D v) : even Q →ₐ[K] even D :=
  even.lift Q
    { bilin := c • (even.ι D).bilin
      contract := fun x => by
        simp only [LinearMap.smul_apply, EvenHom.contract, h, map_mul, Algebra.smul_def]
      contract_mid := fun x y z => by
        simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, EvenHom.contract_mid, h,
          smul_smul, mul_assoc]
        rw [mul_comm c (D y)] }

theorem scaleEven_pair (Q D : QuadraticForm K M) (c : K)
    (h : ∀ v, Q v = c * D v) (x y : M) :
    scaleEven Q D c h ((even.ι Q).bilin x y) = c • (even.ι D).bilin x y :=
  even.lift_ι Q _ x y

theorem scaleEven_comp (Q D : QuadraticForm K M) (c d : K) (hc : c * d = 1)
    (h : ∀ v, Q v = c * D v) (g : ∀ v, D v = d * Q v) :
    (scaleEven D Q d g).comp (scaleEven Q D c h) = AlgHom.id K _ := by
  ext x y : 4
  change scaleEven D Q d g (scaleEven Q D c h ((even.ι Q).bilin x y)) = (even.ι Q).bilin x y
  rw [scaleEven_pair, map_smul, scaleEven_pair, smul_smul, hc, one_smul]

def scaleEquiv (Q D : QuadraticForm K M) (c : K) (hc : c ≠ 0)
    (h : ∀ v, Q v = c * D v) : even Q ≃ₐ[K] even D :=
  let g : ∀ v, D v = c⁻¹ * Q v := fun v => by rw [h, inv_mul_cancel_left₀ hc]
  AlgEquiv.ofAlgHom (scaleEven Q D c h) (scaleEven D Q c⁻¹ g)
    (scaleEven_comp _ _ _ _ (inv_mul_cancel₀ hc) _ _)
    (scaleEven_comp _ _ _ _ (mul_inv_cancel₀ hc) _ _)

/-- An isometry induces the restriction of the ordinary Clifford map. -/
def subEven (f : Q →qᵢ Q') : even Q →ₐ[K] even Q' :=
  even.lift Q
    { bilin := (even.ι Q').bilin.compl₁₂ f.toLinearMap f.toLinearMap
      contract := fun x => by
        change (even.ι Q').bilin (f x) (f x) = _
        rw [EvenHom.contract, f.map_app]
      contract_mid := fun x y z => by
        change (even.ι Q').bilin (f x) (f y) * (even.ι Q').bilin (f y) (f z) =
          Q y • (even.ι Q').bilin (f x) (f z)
        rw [EvenHom.contract_mid, f.map_app] }

theorem subEven_pair (f : Q →qᵢ Q') (x y : M) :
    subEven f ((even.ι Q).bilin x y) = (even.ι Q').bilin (f x) (f y) :=
  even.lift_ι Q _ x y

theorem subEven_val (f : Q →qᵢ Q') (x : even Q) :
    (subEven f x).val = CliffordAlgebra.map f x.val := by
  have a : (even Q').val.comp (subEven f) =
      (CliffordAlgebra.map f).comp (even Q).val := by
    ext x y : 4
    change (subEven f ((even.ι Q).bilin x y)).val = CliffordAlgebra.map f (ι Q x * ι Q y)
    rw [subEven_pair]
    change ι Q' (f x) * ι Q' (f y) = CliffordAlgebra.map f (ι Q x * ι Q y)
    rw [map_mul, map_apply_ι, map_apply_ι]
  exact DFunLike.congr_fun a x

theorem subEven_injective [Invertible (2 : K)] (f : Q →qᵢ Q')
    (hf : Function.Injective f) : Function.Injective (subEven f) := by
  intro x y h
  apply Subtype.ext
  apply injective_map f hf
  rw [← subEven_val, ← subEven_val, h]

end
end KSFinal
