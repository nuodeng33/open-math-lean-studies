import RgGraph

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable {ι : Type} [Fintype ι] (u v : ι → V)
variable (rows : ∀ z, (∑ i, B (v i) z • u i) = z)
variable (A : Module.End K V)

include rows in
theorem straight : (∑ i, mat B (A (u i)) (v i)) = A := by
  apply LinearMap.ext; intro x
  have h := congrArg (fun z => A z) (rows x)
  simp only [LinearMap.sum_apply,mat_apply]
  simpa only [map_sum,map_smul] using h

include rows in
theorem turn (inj : Function.Injective B) (sk : Preserves B A)
    (s : K) (flip : ∀ x y, B x y = s * B y x) :
    (∑ i, mat B (v i) (A (u i))) = (-s) • A := by
  apply LinearMap.ext; intro x
  apply inj; apply LinearMap.ext; intro y
  have h := congrArg (fun z => B (A z) x) (rows y)
  simp only [map_sum,map_smul, LinearMap.sum_apply,LinearMap.smul_apply, smul_eq_mul] at h
  simp only [LinearMap.sum_apply,mat_apply,map_sum,map_smul,LinearMap.smul_apply,smul_eq_mul]
  calc
    _ = B (A y) x := by
      rw [← h]
      exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
    _ = -s * B (A x) y := by
      rw [eq_neg_of_add_eq_zero_left (sk y x), flip y (A x)]
      ring

end RootGroups
