import QuadForceScalar

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)

variable {J : Type*} [Fintype J] {u v : J → V}

theorem reverse_frame (h : ∀ z, (∑ i, B.b (u i) z • v i) = z) (x : V) :
    (∑ i, B.b x (v i) • u i) = x := by
  apply detect B
  intro z
  conv => rhs; rw [← h z]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem twice (h : ∀ z, (∑ i, B.b (u i) z • v i) = z)
    {A : Module.End K V} (ha : skew B A) :
    (∑ i, gen B (u i) (A (v i))) = (2:K) • A := by
  apply LinearMap.ext
  intro z
  have h₁ := congrArg A (h z)
  rw [map_sum] at h₁
  simp only [map_smul] at h₁
  have h₂ : ∀ i, B.b z (A (v i)) = - B.b (A z) (v i) :=
    fun i => eq_neg_of_add_eq_zero_right (ha z (v i))
  simp only [LinearMap.sum_apply,gen_at,h₂,neg_smul,sub_neg_eq_add,Finset.sum_add_distrib,
    h₁,reverse_frame B h,LinearMap.add_apply,two_smul]

end QuadForce
