import RgGraph

namespace RootGroups
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable (B : V →ₗ[K] V →ₗ[K] K)

def sym (x y : V) := mat B x y + mat B y x

theorem shear (sk : ∀ x y, B x y = -B y x) (v w : V) :
   mat B v v * mat B w w - mat B w w * mat B v v = B v w • sym B v w := by
  rw [mat_mul,mat_mul,sk w v,neg_smul,sub_neg_eq_add,← smul_add,sym]

theorem shear_step (sk : ∀ x y, B x y = -B y x) (u v w : V) :
    sym B u v * mat B w w - mat B w w * sym B u v =
      B v w • sym B u w + B u w • sym B v w := by
  unfold sym
  rw [add_mul,mul_add,mat_mul,mat_mul,mat_mul,mat_mul,
    sk w u,sk w v,neg_smul,neg_smul,smul_add,smul_add]
  abel

variable {S : Set V} (L : Submodule K (Module.End K V))

theorem path_sym (sk : ∀ x y, B x y = -B y x)
    (closed : Bracket L) (root : ∀ v ∈ S, mat B v v ∈ L)
    (u v : V) (h : u ∈ S) (way : Path B S u v) : sym B u v ∈ L := by
  induction way with
  | refl => exact L.add_mem (root u h) (root u h)
  | @edge v w _ hv hw a ih =>
    have one : sym B v w ∈ L := by
      apply (L.smul_mem_iff a).mp
      rw [← shear B sk]
      exact closed _ (root v hv) _ (root w hw)
    have t := closed _ ih _ (root w hw)
    rw [shear_step B sk] at t
    apply (L.smul_mem_iff a).mp
    simpa using L.sub_mem t (L.smul_mem (B u w) one)

end RootGroups
