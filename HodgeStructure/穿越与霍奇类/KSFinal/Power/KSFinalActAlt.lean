import KSFinalAction

open CliffordAlgebra
namespace KSFinal
noncomputable section

variable {K M N : Type*} [Field K]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {Q : QuadraticForm K M} {Q' : QuadraticForm K N}


variable [Invertible (2 : K)]

/-- A multilinear operation using only the vector-level maps in End(W). -/
def actProduct (Q : QuadraticForm K M) (u : M) (j : ℕ) :
    TensorPower K j M →ₗ[K] Module.End K (even Q) :=
  PiTensorProduct.lift ((MultilinearMap.mkPiAlgebraFin K j (Module.End K (even Q))).compLinearMap
    fun _ => act Q u)

theorem actProduct_word (Q : QuadraticForm K M) (u : M) (j : ℕ) (v : Fin j → M) :
    actProduct Q u j (PiTensorProduct.tprod K v) = ((List.ofFn v).map (act Q u)).prod := by
  rw [actProduct,PiTensorProduct.lift.tprod,MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebraFin_apply,List.map_ofFn]
  rfl

theorem actProduct_val (Q : QuadraticForm K M) (u : M) (j : ℕ) (v : Fin j → M) (x : even Q) :
    (actProduct Q u j (PiTensorProduct.tprod K v) x).val =
    (Q u)^(j/2) • ((List.ofFn fun i => ι Q (v i)).prod * x.val * rightLetter Q u j) := by
  rw [actProduct_word,act_word,List.length_ofFn,right_power,mul_smul_comm,List.map_ofFn]
  rfl

def evaluate (x : even Q) : (Module.End K (even Q)) →ₗ[K] CliffordAlgebra Q where
  toFun T := (T x).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Invertible (2:K)] in
theorem evaluate_val (x : even Q) (T : Module.End K (even Q)) :
    evaluate x T = (T x).val := rfl

/-- Normalized alternating multiplication of the degree-one copy is exactly
    the exterior-power observation, up to a known nonzero scalar. -/
theorem actProduct_alt [CharZero K] [FiniteDimensional K M]
    (Q : QuadraticForm K M) (u : M) (j : ℕ) :
    (actProduct Q u j).comp (altSection K M j) = (Q u)^(j/2) • observe Q u j := by
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro v
  rw [LinearMap.compAlternatingMap_apply,LinearMap.compAlternatingMap_apply,
      LinearMap.comp_apply,LinearMap.smul_apply]
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change evaluate x (actProduct Q u j (altSection K M j (exteriorPower.ιMulti K j v))) =
    evaluate x ((Q u)^(j/2) • observe Q u j (exteriorPower.ιMulti K j v))
  simp only [altSection, LinearMap.smul_apply,exteriorPower.toTensorPower_apply_ιMulti,
    map_smul,map_sum,Units.smul_def,map_zsmul,evaluate_val,actProduct_val,observe_formula,
    Finset.sum_mul,smul_mul_assoc,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [smul_comm (σ.sign : ℤ) ((Q u)^(j/2)),smul_comm _ ((Q u)^(j/2))]

end
end KSFinal
