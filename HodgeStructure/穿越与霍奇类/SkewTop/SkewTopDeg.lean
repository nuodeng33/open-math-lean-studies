import SkewTopSub

namespace SkewTop

open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}

theorem remaining_skew (h : Skew B) {x y : V} (hp : B x y = 1) :
    Skew (onRest B x y) := by
  refine ⟨fun u v => h.flip u v, fun z hz => ?_⟩
  apply Subtype.ext
  change (z:V) = 0
  apply h.left
  intro w
  rw [← project_read h z w]
  exact hz ⟨_, lands h hp w⟩

def entry : Bool → Bool → ℚ
  | false, true => 1
  | true, false => -1
  | _, _ => 0

def cell (x y : V) (b : Bool) := if b then y else x

theorem cell_test (h : Skew B) {x y : V} (hp : B x y = 1) (b c : Bool) :
    B (cell x y b) (cell x y c) = entry b c := by
  have hv := h.flip y x
  rw [hp] at hv
  cases b <;> cases c <;> simp [cell, entry, diagonal h, hp, hv]

end SkewTop
