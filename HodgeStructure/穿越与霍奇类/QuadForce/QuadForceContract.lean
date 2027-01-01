import QuadForceTrace

namespace QuadForce

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (B : Form K V)

theorem contract [FiniteDimensional K V] {F : V →ₗ[K] V →ₗ[K] K}
    {a b c : K} (h : ∀ u v z w, F u v * B.b z w =
      a * B.b u v * B.b z w + b * B.b u z * B.b v w + c * B.b z v * B.b u w)
    (x y : V) : (Module.finrank K V : K) * F x y =
       ((Module.finrank K V : K) * a + b + c) * B.b x y := by
  obtain ⟨p,q,hf,hd⟩ := full_frame B
  have H := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (Module.finrank K V))) = Finset.univ) (fun i _ => h x y (p i) (q i))
  simp only [hd,mul_one,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc] at H
  rw [← Finset.mul_sum, ← Finset.mul_sum,trace_one B hf,trace_two B hf] at H
  rw [H]
  ring

end QuadForce
