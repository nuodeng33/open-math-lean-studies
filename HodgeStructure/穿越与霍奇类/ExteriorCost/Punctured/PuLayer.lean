import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Basic
import Mathlib.Tactic.Abel

noncomputable section

namespace Punctured

structure Page where
  H : Type
  [inst : Ring H]
  grade : ℕ → AddSubgroup H
  cup : ∀ {i j} {x y : H}, x ∈ grade i → y ∈ grade j → x*y ∈ grade (i+j)

attribute [instance] Page.inst

structure Pull (C D : Page) where
  f : C.H →+* D.H
  degree : ∀ {i} {u : C.H}, u ∈ C.grade i → f u ∈ D.grade i

structure Edge (n : ℕ) (C D : Page) extends Pull C D where
  E : Page
  r : Pull C E
  g : E.H →+ C.H
  res : D.H →+ E.H
  pole : D.H
  tone : pole ∈ D.grade 1
  square : pole * pole = 0
  anti : ∀ {w : C.H}, w ∈ C.grade 1 → f w * pole = -(pole * f w)
  surj : ∀ {w : E.H}, w ∈ E.grade n → ∃ v ∈ C.grade n, r.f v = w
  inj : ∀ {w : C.H}, w ∈ C.grade (n+1) → r.f w = 0 → w = 0
  principal : ∀ {w : C.H}, w ∈ C.grade n → g (r.f w) = 0
  left : ∀ {w : C.H}, w ∈ C.grade (n+2) → f w = 0 → ∃ v ∈ E.grade n, g v = w
  right : ∀ {w : D.H}, w ∈ D.grade (n+1) → res w = 0 → ∃ v ∈ C.grade (n+1), f v = w
  rmid : ∀ {w : D.H}, w ∈ D.grade (n+1) → res w ∈ E.grade n
  rout : ∀ {w : C.H}, w ∈ C.grade (n+2) → res (f w) = 0
  delta : ∀ {i} {w : C.H}, w ∈ C.grade i → res (pole * f w) = r.f w

variable {n : ℕ} {C D : Page} (e : Edge n C D)

theorem Edge.full {w : C.H} (hw : w ∈ C.grade (n+2)) (zero : e.f w = 0) : w = 0 := by
  obtain ⟨v,hv,eq⟩ := e.left hw zero
  obtain ⟨x,hx,r⟩ := e.surj hv
  rw [← eq,← r,e.principal hx]

theorem Edge.middle {w : D.H} (hw : w ∈ D.grade (n+1)) :
    ∃ a ∈ C.grade (n+1), ∃ b ∈ C.grade n, w = e.f a + e.pole * e.f b := by
  obtain ⟨b,hb,r⟩ := e.surj (e.rmid hw)
  have g : e.pole * e.f b ∈ D.grade (n+1) := by
    rw [Nat.add_comm]
    exact D.cup e.tone (e.degree hb)
  have z : e.res (w - e.pole * e.f b) = 0 := by
    rw [map_sub,e.delta hb,r,sub_self]
  obtain ⟨a,ha,h⟩ := e.right (sub_mem hw g) z
  exact ⟨a,ha,b,hb,by rw [h,sub_add_cancel]⟩

end Punctured
