module

public import TR03.ReverseX
public import TR03.ReverseY
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A reverse reduction at fixed complementary size. Every balanced
positive spectrum admits a positive extension whose ratio loses at most
a universal factor. There is no attainment hypothesis on the spectrum. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TR03
open Finset
variable {n k r : ℕ}

namespace Reverse

theorem combine {x X y Y a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hX : 0 < X) (hy : 0 ≤ y)
    (h₁ : (a/(28*b)) * X ≤ x) (h₂ : b * y ≤ 24*a * Y) :
    y/x ≤ 672*(Y/X) := by
  rw [← mul_div_assoc,div_le_div_iff₀ hx hX]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at h₁
  apply le_of_mul_le_mul_left _ (mul_pos ha hb)
  linarith only [mul_le_mul_of_nonneg_right h₁ (mul_nonneg hb.le hy),
    mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ 28*b*x)]

theorem precision_extension {μ : Fin (2*r) → ℝ} (hμ : Positive μ)
    (hr : 0 < r) (hn : 2*r < n) (hk : k+r=n) :
    ∃ l : Fin n → ℝ, Positive l ∧ y r (recip μ)/x r (recip μ) ≤ 672*(y k l/x k l) := by
  obtain ⟨S,u,hu,hs,hw,hlo,hhi⟩ := cutoff hμ hr
  let e : S ↪ Fin n :=
    ⟨fun i => Fin.castLE hn.le i.val,(Fin.castLE_injective hn.le).comp Subtype.val_injective⟩
  have hr' : (0:ℝ)<r := Nat.cast_pos.mpr hr
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr (by omega)
  have hrn : (r:ℝ) ≤ n := by exact_mod_cast (show r ≤ n by omega)
  let δ := (r:ℝ)*u/n
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ u := by
    unfold δ
    rw [div_le_iff₀ hn',mul_comm u]
    exact mul_le_mul_of_nonneg_right hrn hu.le
  have hm : n*δ ≤ r*u := by
    unfold δ
    rw [mul_div_cancel₀ _ hn'.ne']
  let l := inflate e (fun i => μ i.val) δ
  have hl : Positive l := inflated_pos e (fun i => hμ i.val) hd
  have hy := bound_y hμ hl hr hn.le hk (upper_rho hμ hr hw e hu hd hd' hm hlo)
  have ht (i : Fin (2*r)) (hi : i ∉ S) : ((r:ℝ)/(28*n))*μ i ≤ δ := by
    refine (mul_le_mul_of_nonneg_left (hhi i hi) (by positivity : 0 ≤ (r:ℝ)/(28*n))).trans ?_
    unfold δ
    field_simp
    norm_num
  have hx := bound_x hμ e hr hn hk hs hd ht
  have hkb : r < Fintype.card (Fin (2*r)) := by rw [Fintype.card_fin]; omega
  have hkf : k < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
  refine ⟨recip l,recip_pos hl,?_⟩
  exact combine hr' hn' (x_pos (recip_pos hμ) hkb) (x_pos (recip_pos hl) hkf)
    (y_pos (recip_pos hμ) hkb).le hx hy

end Reverse

theorem reverse_precision_spectrum (hr : 0 < r) (hn : 2*r ≤ n) (hk : k+r=n)
    {l : Fin (2*r) → ℝ} (hl : Positive l) :
    ∃ w : Fin n → ℝ, Positive w ∧ y r l/x r l ≤ 672*(y k w/x k w) := by
  rcases hn.eq_or_lt with h | h
  · have he : k=r := by omega
    subst k
    subst n
    have hm : r < Fintype.card (Fin (2*r)) := by rw [Fintype.card_fin]; omega
    refine ⟨l,hl,le_mul_of_one_le_left ?_ (by norm_num)⟩
    exact div_nonneg (y_pos hl hm).le (x_pos hl hm).le
  have hh := Reverse.precision_extension (recip_pos hl) hr h hk
  rwa [recip_recip] at hh

/-- Reverse comparison for k at least as large as the complementary size r. -/
theorem reverse_precision (hr : 0 < r) (hn : 2*r ≤ n) (hk : k+r=n) :
    R (2*r) r ≤ 672 * R n k := by
  have hp : Positive (fun _ : Fin (2*r) => (1:ℝ)) := fun _ => one_pos
  refine csSup_le ⟨_,_,hp,rfl⟩ ?_
  rintro _ ⟨l,hl,rfl⟩
  obtain ⟨w,hw,he⟩ := reverse_precision_spectrum hr hn hk hl
  exact he.trans (mul_le_mul_of_nonneg_left (ratio_le_R (by omega : k < n) hw) (by norm_num))

end TR03
