import SkewTopPair

namespace SkewTop

open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}

noncomputable def onRest (B : Form V) (x y : V) : Form (rest B x y) :=
  { toFun := fun z => (B z).domRestrict _
    map_add' := fun a b => by
      ext c
      change B (a.val+b.val) c = B a c + B b c
      rw [map_add,LinearMap.add_apply]
    map_smul' := fun a b => by
      ext c
      change B (a • b.val) c = a * B b c
      rw [map_smul,LinearMap.smul_apply,smul_eq_mul] }

noncomputable def project (B : Form V) (x y z : V) :=
  z + (B y z) • x - (B x z) • y

theorem lands (h : Skew B) {x y : V} (hp : B x y = 1) (z : V) :
    project B x y z ∈ rest B x y := by
  have hy := h.flip y x
  rw [hp] at hy
  apply LinearMap.mem_ker.mpr
  apply Prod.ext
  · change B x (project B x y z) = 0
    simp [project, diagonal h, hp]
  · change B y (project B x y z) = 0
    simp [project, diagonal h, hy]

theorem project_read (h : Skew B) {x y : V} (z : rest B x y) (u : V) :
    B z (project B x y u) = B z u := by
  obtain ⟨hx,hy⟩ := vanish z
  simp [project, h.flip z x, h.flip z y, hx, hy]

end SkewTop
