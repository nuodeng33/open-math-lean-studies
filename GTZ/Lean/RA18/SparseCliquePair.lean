module

public import RA18.SparseCliqueEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A two-deletion test obtained by completing a square. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Clique
open Matrix Finset
variable {r : ℕ}

private theorem scalar_pair (a b g s t l : ℝ) (hl : 0 < l)
    (hn : 0 < s^2+t^2) (h : ∀ z : ℝ, 0 ≤ 2*g*s*t-2*z*(a*s+b*t)+l*z^2) :
    2*g*a*b ≤ l*g^2 := by
  have hc := h ((a*s+b*t)/l)
  field_simp at hc
  have he : (a*s+b*t)^2 ≤ 2*l*g*s*t := by linarith only [hc]
  by_contra! hu
  have hg : 0 < g*a*b := by nlinarith only [hu,mul_nonneg hl.le (sq_nonneg g)]
  have ha : a ≠ 0 := fun h => by simp [h] at hg
  have hb : b ≠ 0 := fun h => by simp [h] at hg
  have hs : s ≠ 0 := by
    intro hz
    subst s
    simp only [mul_zero,zero_add,zero_mul,sq_nonpos_iff] at he
    have ht := (mul_eq_zero.mp he).resolve_left hb
    simp [ht] at hn
  have ht : t ≠ 0 := by
    intro hz
    subst t
    simp [ha,hs] at he
  have hh : 0 < g*s*t := by
    have hg' : g ≠ 0 := fun h => by simp [h] at hg
    have hn' := mul_ne_zero (mul_ne_zero hg' hs) ht
    exact lt_of_le_of_ne (by linarith only [h 0]) hn'.symm
  have he' : 0 ≤ 2*l*g*s*t - 4*a*b*s*t := by linarith only [he,sq_nonneg (a*s-b*t)]
  linarith only [mul_lt_mul_of_pos_right hu hh,mul_nonneg (sq_nonneg g) he']

theorem pair_bound {u v x : Fin r → ℝ} (hu : sq u = 1) (hv : sq v = 1)
    (hx : x ≠ 0) (b : Fin r → ℝ)
    (h : sq x + (b ⬝ᵥ x)^2 ≤ (u ⬝ᵥ x)^2 + (v ⬝ᵥ x)^2) :
    2 * (u ⬝ᵥ v) * (u ⬝ᵥ b) * (v ⬝ᵥ b) ≤ (1+sq b) * (u ⬝ᵥ v)^2 := by
  have hp : 0 < sq x :=
    lt_of_le_of_ne (sq_nonnegative _) (Ne.symm fun hz => hx ((sq_zero_iff x).mp hz))
  have hn : 0 < (u ⬝ᵥ x)^2 + (v ⬝ᵥ x)^2 := by linarith only [h,hp,sq_nonneg (b ⬝ᵥ x)]
  refine scalar_pair _ _ _ _ _ _ (add_pos_of_pos_of_nonneg one_pos (sq_nonnegative _)) hn ?_
  intro z
  have he := sq_nonnegative (x - (u ⬝ᵥ x) • u - (v ⬝ᵥ x) • v + z • b)
  rw [sq_dot] at he hu hv h ⊢
  simp only [add_dotProduct,sub_dotProduct,smul_dotProduct,dotProduct_add,dotProduct_sub,
    dotProduct_smul,smul_eq_mul,hu,hv,dotProduct_comm x u,dotProduct_comm x v,
    dotProduct_comm x b,dotProduct_comm v u,dotProduct_comm b u,dotProduct_comm b v] at he
  linarith only [he,h,sq_nonneg (b ⬝ᵥ x-z)]

end RA18.Weight.Clique
