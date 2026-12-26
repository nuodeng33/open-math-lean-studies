module

public import RA18.SparseSplitScale
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Slack changes for a selection that uses exactly one of the two copies.
All arguments at a contact are algebraic and hold for either sign. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r : ℕ}
  {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {S : Finset ι} {i : ι}
  {h x : Fin r → ℝ} {s : ℝ}

def moved (A : Matrix ι (Fin r) ℝ) (w : ι → ℝ) (S : Finset ι) (i : ι)
    (h : Fin r → ℝ) (s : ℝ) (x : Fin r → ℝ) :=
  gap A w S x + 2*s*(A *ᵥ x) i * (h ⬝ᵥ x) + (1-w i)*s^2*(h ⬝ᵥ x)^2

theorem move_detected (hp : ∀ y, 0 ≤ gap A w S y)
    (hx : gap A w S x = 0) (ha : (A *ᵥ x) i ≠ 0) (h₁ : h ≠ 0) (h₂ : h ⬝ᵥ x = 0)
    (hs : s ≠ 0) : ∃ y, moved A w S i h s y < 0 := by
  have hh : h ⬝ᵥ h ≠ 0 := fun he => h₁ (dotProduct_self_eq_zero.mp he)
  let c := 2*s*(A *ᵥ x) i * (h ⬝ᵥ h)
  have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hs) ha) hh
  have he (t : ℝ) :
      moved A w S i h s (h+t • x) = moved A w S i h s h + t*c := by
    unfold moved c
    rw [gap_translate hp hx,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,
      dotProduct_add,dotProduct_smul,h₂]
    simp only [smul_eq_mul]
    ring
  refine ⟨h+(-(moved A w S i h s h + 1)/c) • x,?_⟩
  rw [he,div_mul_cancel₀ _ hc]
  linarith

theorem move_missed (hm : Minimum A w) (hS : S.card = r) (hi : i ∈ S)
    (hp : ∀ y, 0 ≤ gap A w S y) (hx : gap A w S x = 0)
    (ha : (A *ᵥ x) i = 0) (h₂ : h ⬝ᵥ x ≠ 0)
    (hs : s ≠ 0) : ∃ y, moved A w S i h s y < 0 := by
  classical
  have hc : (S.erase i).card < r := hS ▸ card_erase_lt_of_mem hi
  obtain ⟨v,hv,he⟩ := small_cut A hc
  have hv' : gap A w S v = ((A *ᵥ v) i)^2 - cost A w v := by
    rw [gap,← sum_erase_add _ _ hi]
    rw [sum_eq_zero (fun j hj => by rw [he j hj,zero_pow (by decide : 2 ≠ 0)]),zero_add]
  let t := -((A *ᵥ v) i+s*(h ⬝ᵥ v))/(s*(h ⬝ᵥ x))
  let y := v+t • x
  have hy : (A *ᵥ y) i = (A *ᵥ v) i := by
    simp only [y,mulVec_add,mulVec_smul,Pi.add_apply,Pi.smul_apply,ha,smul_zero,add_zero]
  have ht : s*(h ⬝ᵥ y) = -(A *ᵥ v) i := by
    have hu : t*(s*(h ⬝ᵥ x)) = -((A *ᵥ v) i+s*(h ⬝ᵥ v)) :=
      div_mul_cancel₀ _ (mul_ne_zero hs h₂)
    rw [show y = v+t • x from rfl,dotProduct_add,dotProduct_smul,smul_eq_mul]
    linarith
  refine ⟨y,?_⟩
  have hq : gap A w S y = gap A w S v := gap_translate hp hx v t
  rw [moved,hq,hy,hv']
  calc
    _ = -cost A w v - w i*(s*(h ⬝ᵥ y))^2 := by rw [← neg_eq_iff_eq_neg.mpr ht];ring
    _ < 0 := sub_neg.mpr ((neg_neg_of_pos (cost_pos hm.full hm.pos hv)).trans_le
      (mul_nonneg (hm.pos _).le (sq_nonneg _)))

end RA18.Weight
