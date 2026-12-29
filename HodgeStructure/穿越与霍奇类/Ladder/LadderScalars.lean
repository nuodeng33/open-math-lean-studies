import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace SlopeOrders
variable {r m c μ N k f e : ℚ}

theorem balance (hm : m ≠ 0) (hf : f = m-1064*c*k)
    (h : 2*m*r + e*(m+1064*c*k) + f*(e-4*k*m) = 0) :
    r+e = 2*k*f := by
  apply mul_left_cancel₀ (show 2*m ≠ 0 by simp [hm])
  linear_combination h - e * hf

theorem eliminate (hk : k ≠ 0) (hf : f = m-1064*c*k) (he : e = -N+512*k*m)
    (hb : r+e = 2*k*f)
    (ht : 1064*r*k*μ = 2*m*r+e*m-f*N) :
    532*r*(μ-c) = f*(f-255*m) := by
  apply mul_left_cancel₀ (show 2*k ≠ 0 by simp [hk])
  linear_combination ht - r * hf - f * he + (m+f) * hb

theorem cost (hf : f = m-1064*c*k) (he : e = -N+512*k*m)
    (hb : r+e = 2*k*f) :
    532*c*(N-r) = (m-f)*(256*m-f) := by
  linear_combination 532*c * he - 532*c * hb + (256*m-f)*hf

theorem nonzeroEntry (hr : 0 < r) (hN : 0 < N) (hu : 0 < μ)
    (he : e = -N+512*k*m) (hb : r+e = 2*k*f)
    (ht : 1064*r*k*μ = 2*m*r+e*m-f*N) :
    e ≠ 0 := by
  intro h
  have hkm : 0 < k*m := by linarith
  have hpos : 0 < 1064*r*(k*m)*μ := by positivity
  have t0 : 1064*r*k*μ = -254*m*r := by
    linear_combination ht - f*he + 256*m*hb + (f-255*m)*h
  have h1 := congrArg (fun q => q*m) t0
  change 1064*r*k*μ*m = -254*m*r*m at h1
  nlinarith only [hpos,h1,mul_nonneg hr.le (sq_nonneg m)]

theorem twoSides (hr : 0 < r) (hm : m ≠ 0) (hc : 0 < c)
    (hμ : c < μ) (hN : r < N)
    (hp : 532*r*(μ-c) = f*(f-255*m))
    (hd : 532*c*(N-r) = (m-f)*(256*m-f)) :
    f/m < 0 ∨ 256 < f/m := by
  have h1 : 0 < f*(f-255*m) := hp ▸ mul_pos (by positivity) (sub_pos.mpr hμ)
  have h2 : 0 < (m-f)*(256*m-f) := hd ▸ mul_pos (by positivity) (sub_pos.mpr hN)
  rcases lt_or_gt_of_ne hm with h|h
  · rw [div_lt_iff_of_neg h,lt_div_iff_of_neg h]
    by_contra! h0
    rcases mul_pos_iff.mp h1 with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases mul_pos_iff.mp h2 with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith
  · rw [div_lt_iff₀ h,lt_div_iff₀ h]
    by_contra! h0
    rcases mul_pos_iff.mp h1 with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases mul_pos_iff.mp h2 with ⟨_,_⟩ | ⟨_,_⟩ <;> linarith

end SlopeOrders
