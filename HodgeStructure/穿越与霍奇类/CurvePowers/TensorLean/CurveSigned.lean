import CurveSlots

/-! Three protected choices, with coefficients 1, 1 and -1. -/
namespace CurveTensor

structure Edge (I V : Type*) where
  i : I
  j : I
  x : V
  y : V
  z : V
  w : V

namespace Edge

variable {I V B : Type*} [AddCommGroup V] [AddCommGroup B] [DecidableEq I]

def addAt (e : Edge I V) (a b : V) (t : I → V) : I → V :=
  t + Pi.single e.i a + Pi.single e.j b

def visit (e : Edge I V) (a b : V) : Forms I V B →+ Forms I V B :=
  AddMonoidHom.mk' (fun F t => F (e.addAt a b t)) (by intro f g; rfl)

def signed (e : Edge I V) (n : ℤ) : Forms I V B →+ Forms I V B :=
  e.visit e.x (n • e.z) + e.visit e.y (n • (e.w - e.z)) -
    e.visit (e.x + e.y) (n • e.w)

def two (e : Edge I V) (a b : V) : Forms I V B →+ Forms I V B :=
  (jump e.i a).comp (jump e.j b)

def paired (e : Edge I V) : Forms I V B →+ Forms I V B :=
  e.two e.x e.z + e.two e.y (e.w - e.z) - e.two (e.x + e.y) e.w

theorem visit_expansion (e : Edge I V) (a b : V) (F : Forms I V B) :
    e.visit a b F = F + jump e.i a F + jump e.j b F + e.two a b F := by
  funext t
  change F (t + Pi.single e.i a + Pi.single e.j b) =
    F t + jump e.i a F t + jump e.j b F t + jump e.i a (jump e.j b F) t
  simp only [jump_apply]
  abel

theorem two_scale (e : Edge I V) {F : Forms I V B} (hf : Separate F)
    (a b : V) (n : ℤ) :
    e.two a (n • b) F = n • e.two a b F := by
  unfold two
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, jump_scale hf, map_zsmul]

theorem cancellation (e : Edge I V) {F : Forms I V B} (hf : Separate F) (n : ℤ) :
    e.signed n F - F = n • e.paired F := by
  have hs : jump e.j (e.w - e.z) F = jump e.j e.w F - jump e.j e.z F :=
    map_sub (slope hf e.j) e.w e.z
  simp only [signed, paired, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
    visit_expansion, offset_additive hf, jump_scale hf, two_scale e hf, hs]
  simp only [smul_add, smul_sub]
  abel

theorem two_sep (e : Edge I V) {F : Forms I V B} (hf : Separate F) (a b : V) :
    Separate (e.two a b F) :=
  jump_separate (jump_separate hf _ _) _ _

theorem two_old (e : Edge I V) {F : Forms I V B} {i : I} (h : Absent F i) (a b : V) :
    Absent (e.two a b F) i :=
  jump_annihilates (jump_annihilates h _ _) _ _

theorem two_left (e : Edge I V) {F : Forms I V B} (hf : Separate F) (a b : V) :
    Absent (e.two a b F) e.i :=
  fun c => jump_separate hf e.j b e.i c a

theorem two_right (e : Edge I V) {F : Forms I V B} (hf : Separate F) (a b : V) :
    Absent (e.two a b F) e.j :=
  jump_annihilates (fun c => hf e.j c b) e.i a

theorem two_drop (e : Edge I V) {F : Forms I V B}
    (h : Absent F e.i ∨ Absent F e.j) (a b : V) : e.two a b F = 0 := by
  change jump e.i a (jump e.j b F) = 0
  rcases h with h | h
  · rw [jump_comm, h, map_zero]
  · rw [h, map_zero]

theorem two_unused (e : Edge I V) {F : Forms I V B} {s : I}
    (hi : s ≠ e.i) (hj : s ≠ e.j) (h : Vanishes F s) (a b : V) :
    Vanishes (e.two a b F) s :=
  jump_vanishes (jump_vanishes h hj b) hi a

end Edge
end CurveTensor
