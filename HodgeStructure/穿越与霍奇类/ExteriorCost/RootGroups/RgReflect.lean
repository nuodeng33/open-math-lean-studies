import RgAct

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable [NeZero (2:K)]

def mirror (v : V) : Module.End K V := 1 - (2:K) • mat B v v

theorem cross_zero (symB : ∀ v w, B v w = B w v)
    (X : Module.End K V) (sk : Preserves B X) (v : V) :
    mat B v v * X * mat B v v = 0 := by
  have h := sk v v
  rw [symB (X v) v, ← two_mul] at h
  have z := (mul_eq_zero.mp h).resolve_left two_ne_zero
  apply LinearMap.ext; intro w
  simp only [mul_apply_eq_comp,mat_apply,map_smul,z,smul_zero,
     zero_smul,LinearMap.zero_apply]

theorem mirror_act (symB : ∀ v w, B v w = B w v)
    (J : Submodule K (Module.End K V)) (v : V)
    (sk : ∀ X ∈ J, Preserves B X)
    (stay : ∀ X ∈ J, mirror B v * X * mirror B v ∈ J) :
    act J (mat B v v) (mat B v v) := by
  intro X h
  have a := J.sub_mem h (stay X h)
  apply (J.smul_mem_iff (two_ne_zero : (2:K) ≠ 0)).mp
  have eq : X - mirror B v * X * mirror B v =
      (2:K) • (mat B v v * X + X * mat B v v) := by
    unfold mirror
    rw [sub_mul, one_mul, sub_mul,mul_sub,mul_sub,mul_one,mul_one,smul_mul_assoc,
      mul_smul_comm, mul_smul_comm,smul_mul_assoc,cross_zero B symB X (sk X h),
      smul_zero,smul_zero,smul_add]
    abel
  rw [← eq]; exact a

end RootGroups
