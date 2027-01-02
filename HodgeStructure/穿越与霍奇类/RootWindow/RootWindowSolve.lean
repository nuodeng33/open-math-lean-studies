import RootWindowBase

namespace RootWindow

open Finset
open scoped Classical

variable {k : Type*} [Field k]
theorem solve {s t : k} (h : s ≠ 0 ∨ t ≠ 0) (c : k) :
    ∃ m n : k, root s t m n = c := by
  unfold root
  rcases h with hs | ht
  · exact ⟨0,c/s, by rw [mul_zero,sub_zero,mul_div_cancel₀ _ hs]⟩
  · exact ⟨-c/t,0, by rw [mul_zero,mul_div_cancel₀ _ ht,zero_sub,neg_neg]⟩

theorem correction (s t m n u : k) :
    root s t (m-u*s) (n-u*t) = root s t m n := by
  unfold root
  ring

end RootWindow
