import RgSum
import RgFrame

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable [FiniteDimensional K V] [CharZero K]

theorem complete (inj : Function.Injective B) (L : Submodule K (Module.End K V))
    (c : K) (flip : ∀ x y, B x y = c * B y x)
    (sq : c * c = 1)
    (all : ∀ v w, mat B v w - c • mat B w v ∈ L)
    (A : Module.End K V) (sk : Preserves B A) :
    A ∈ L := by
  obtain ⟨u,v,r⟩ := rows B inj
  have H : (∑ i, (mat B (A (u i)) (v i) - c • mat B (v i) (A (u i)))) ∈ L :=
    L.sum_mem (fun i _ => all _ _)
  rw [Finset.sum_sub_distrib,← Finset.smul_sum,straight B u v r A,
    turn B u v r A inj sk c flip,smul_smul,mul_neg,sq,neg_smul,one_smul,
    sub_neg_eq_add,← two_smul K] at H
  exact (L.smul_mem_iff (two_ne_zero : (2:K) ≠ 0)).mp H

end RootGroups
