module

public import Fourteen.ThirteenRidges
public import Fourteen.Obstruction

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace Thirteen
open Fourteen

def ratio (p : Fin 13 → Vec) (L : Fin 21 → Form) : ℝ :=
  (L 0 (p 1) / L 1 (p 1)) * L 1 (p 0) / L 0 (p 0)

theorem forced_value {p L} (h : Pattern p L) : 2 * ratio p L + 1 = Real.sqrt 5 :=
  h.anchors.forced_value h.seven

theorem field_of_points {p L} (h : Pattern p L) (K : Subfield ℝ)
    (hp : ∀ i k, p i k ∈ K) : Real.sqrt 5 ∈ K := by
  have ht : ratio p L ∈ K :=
    Anchors.ratio_mem K (p ∘ slot) (L ∘ row) h.anchors (fun i ↦ hp (slot i))
  rw [← forced_value h, two_mul]
  exact K.add_mem (K.add_mem ht ht) K.one_mem

theorem no_rational {p L} (h : Pattern p L) (hr : ∀ i k, ∃ q : ℚ, (q : ℝ) = p i k) :
    False := by
  have hi : Irrational (Real.sqrt 5) := by norm_num
  exact hi (field_of_points h (algebraMap ℚ ℝ).fieldRange hr)

end Thirteen
