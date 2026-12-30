import FolioLayout
namespace Folio
open Finset
variable {I L : Type*} [DecidableEq I] [DecidableEq L]

def read (R : Finset L) (J : Finset I) (f : I → L) (P : L → Finset I → ℚ) :=
  ∏ a ∈ R, P a (slots J f a)

theorem ratio {R : Finset L} {J : Finset I} {f : I → L}
    (b : L → I → ℚ) (P : L → Finset I → ℚ)
    (h : ∀ a ∈ R, valid J (b a) (P a))
    (q : ∀ a ∈ R, isolated (P a) (slots J f a) (J \ slots J f a)) :
    Whole (read R J f P / price R J f b) := by
  unfold read price
  rw [←prod_div_distrib]
  exact w_prod _ _ (fun i hi => normalized (slots_le _ _ _) (h i hi) (q i hi))

theorem no_compensation {R : Finset L} {J : Finset I} {f : I → L}
    (b : L → I → ℚ) (P : L → Finset I → ℚ)
    (ad : ∀ j ∈ J, f j ∈ R)
    (ok : ∀ j ∈ J, Whole (∑ a ∈ R, b a j))
    (h : ∀ a ∈ R, valid J (b a) (P a))
    (q : ∀ a ∈ R, isolated (P a) (slots J f a) (J \ slots J f a)) :
    Whole (read R J f P) := by
  have t := w_mul (ratio b P h q) (column_law R J f b ad ok)
  rwa [div_mul_cancel₀ _ (price_ne _ _ _ _)] at t

end Folio
