import RgGraph

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable (J : Submodule K (Module.End K V))
variable {A C P Q : Module.End K V}

def act (A C : Module.End K V) :=
    ∀ X ∈ J, A * X + X * C ∈ J

theorem trivial_act : act J 0 0 := by
  intro X _
  rw [zero_mul,mul_zero,add_zero]; exact J.zero_mem

theorem sum_act (h : act J A C) (k : act J P Q) : act J (A+P) (C+Q) := by
  intro X hx
  rw [add_mul,mul_add,add_add_add_comm]
  exact J.add_mem (h X hx) (k X hx)

theorem scale_act (h : act J A C) (c : K) : act J (c • A) (c • C) := by
  intro X hx
  rw [smul_mul_assoc,mul_smul_comm,← smul_add]
  exact J.smul_mem c (h X hx)

theorem bracket_act (h : act J A C) (k : act J P Q) :
    act J (A*P-P*A) (Q*C-C*Q) := by
  intro X hx
  have eq : (A*P-P*A)*X + X*(Q*C-C*Q) =
      (A*(P*X+X*Q) + (P*X+X*Q)*C) - (P*(A*X+X*C) + (A*X+X*C)*Q) := by
    simp only [sub_mul,mul_sub,add_mul,mul_add,mul_assoc]
    abel
  rw [eq]
  exact J.sub_mem (h _ (k _ hx)) (k _ (h _ hx))

end RootGroups
