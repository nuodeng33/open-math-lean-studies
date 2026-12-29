import HesseColumns

noncomputable section
namespace CubicChart
variable {K : Type} [Field K] [CharZero K]

def inverseDirection (f : Fin 28 → K) : Fin 28 → K :=
  ∑ i, (f i / scale K i) • moves K i

theorem inverts (f : Fin 28 → K) (x y z : K) :
    TrivSqZeroExt.snd (family x y z (inverseDirection f)).det =
    ∑ i, f i * monomials x y z i := by
  rw [paramEq]
  change evalLin x y z (inverseDirection f) = _
  rw [inverseDirection,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,columns,smul_eq_mul,←mul_assoc,div_mul_cancel₀ _ (scaleNe i)]

theorem universal (f : Fin 28 → K) :
    ∃ c, ∀ x y z : K, TrivSqZeroExt.snd (family x y z c).det =
      ∑ i, f i * monomials x y z i :=
  ⟨inverseDirection f,inverts f⟩

theorem simultaneous :
    ∃ L : (Fin 28 → K) →ₗ[K] (Fin 28 → K), ∀ f x y z,
      TrivSqZeroExt.snd (family x y z (L f)).det = ∑ i, f i * monomials x y z i := by
  refine ⟨{ toFun := inverseDirection
            map_add' := ?_
            map_smul' := ?_ },inverts⟩
  · intro a b
    simp only [inverseDirection,Pi.add_apply,add_div,add_smul,Finset.sum_add_distrib]
  · intro r a
    change inverseDirection (r • a) = r • inverseDirection a
    simp only [inverseDirection,Pi.smul_apply,smul_eq_mul,mul_div_assoc,Finset.smul_sum,smul_smul]


end CubicChart
