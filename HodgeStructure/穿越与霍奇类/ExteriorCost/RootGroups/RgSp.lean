import RgShift
import RgComplete

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

variable [FiniteDimensional K V] [CharZero K]

theorem symplectic (sk : ∀ x y, B x y = -B y x)
    (inj : Function.Injective B) (S : Set V) (conn : Connected B S)
    (span : Submodule.span K S = ⊤)
    (L : Submodule K (Module.End K V))
    (closed : Bracket L) (root : ∀ v ∈ S, mat B v v ∈ L)
    (A : Module.End K V) (h : Preserves B A) :
    A ∈ L := by
  have flip (x y : V) : B x y = (-1:K) * B y x := by rw [neg_one_mul]; exact sk x y
  refine complete B inj L (-1) flip (by ring) ?_ A h
  intro x y
  rw [neg_smul,one_smul,sub_neg_eq_add]
  refine across B span (fun X Y => X + Y ∈ L) ?_ ?_ ?_ ?_ x y
  · rw [add_zero]; exact L.zero_mem
  · intro X Y U W e f
    rw [add_add_add_comm]
    exact L.add_mem e f
  · intro c X Y e
    rw [← smul_add]
    exact L.smul_mem c e
  · exact fun u hu v hv => path_sym B L sk closed root u v hu (conn u hu v hv)

end RootGroups
