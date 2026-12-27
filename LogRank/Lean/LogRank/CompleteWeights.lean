module

public import LogRank.SupplySteps

/-! Complete a partial sum to the prescribed row and column totals.
The addition is one nonnegative product with known total mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Coupling

open LogRank.Positive Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
    {u : X → Y → ℝ} {f : X → Y → Bool} {H B J m : ℕ}

theorem fill (h : Partial f H B J m p q u) (hp : Prior p B) (hq : Prior q B)
    (hj : 0 < J) (hm : m+2*J=B*J) :
    ∃ v : X → Y → ℝ, (∀ x y, 0 ≤ v x y) ∧ mass v = 2*(J:ℝ) ∧
      (∀ x, row (u+v) x = (B:ℝ)*J*p x) ∧ (∀ y, col (u+v) y = (B:ℝ)*J*q y) ∧
      ∀ x y, v x y ≤ (B:ℝ)*J*B*(p x*q y) := by
  let a (x : X) := (B:ℝ)*J*p x-row u x
  let c (y : Y) := (B:ℝ)*J*q y-col u y
  let L := 2*(J:ℝ)
  have hl : 0 < L := by unfold L; positivity
  have he : (m:ℝ)+2*J=(B:ℝ)*J := by exact_mod_cast hm
  have ha (x) : 0 ≤ a x := sub_nonneg.mpr (h.left x)
  have hc (y) : 0 ≤ c y := sub_nonneg.mpr (h.right y)
  have hx : ∑ x, a x = L := by
    unfold a L
    rw [sum_sub_distrib,← mul_sum,hp.one,mul_one,mass_row,h.count]
    linarith
  have hy : ∑ y, c y = L := by
    unfold c L
    rw [sum_sub_distrib,← mul_sum,hq.one,mul_one,mass_col,h.count]
    linarith
  let v := fun x y => a x * c y / L
  have hr (x) : row v x = a x := by
    unfold row v
    simp only [div_eq_mul_inv,← sum_mul,← mul_sum,hy]
    ring_nf
    field_simp
  have hd (y) : col v y = c y := by
    unfold col v
    simp only [div_eq_mul_inv,← sum_mul,hx]
    field_simp
  refine ⟨v,fun x y => div_nonneg (mul_nonneg (ha x) (hc y)) hl.le,?_,?_,?_,?_⟩
  · rw [← mass_row,show row v = a from funext hr,hx]
  · intro x
    rw [show row (u+v) x = row u x + row v x by simp [row,sum_add_distrib],hr]
    unfold a
    ring
  · intro y
    rw [show col (u+v) y = col u y + col v y by simp [col,sum_add_distrib],hd]
    unfold c
    ring
  intro x y
  apply (div_le_iff₀ hl).mpr
  have h₁ : a x ≤ (B:ℝ)*J*p x := sub_le_self _ (sum_nonneg fun y _ => h.pos x y)
  have h₂ : c y ≤ (B:ℝ)*J*q y := sub_le_self _ (sum_nonneg fun x _ => h.pos x y)
  have hz := mul_le_mul h₁ h₂ (hc y) ((ha x).trans h₁)
  apply hz.trans
  unfold L
  have hn := mul_nonneg ((ha x).trans h₁) ((hc y).trans h₂)
  linarith

theorem complete (h : Partial f H B J m p q u) (hp : Prior p B) (hq : Prior q B)
    (hj : 0 < J) (hm : m+2*J=B*J)
    {v : X → Y → ℝ} (hv : ∀ x y, 0 ≤ v x y)
    (hr : ∀ x, row (u+v) x = (B:ℝ)*J*p x) (hc : ∀ y, col (u+v) y = (B:ℝ)*J*q y)
    (hd : ∀ x y, v x y ≤ (B:ℝ)*J*B*(p x*q y)) (hb : 0 < B) :
    let w := ((B:ℝ)*J)⁻¹ • (u+v)
    (∀ x y, 0 ≤ w x y) ∧ mass w = 1 ∧ row w = p ∧ col w = q ∧
      ∀ x y, w x y ≤ ((J:ℝ)*(B:ℝ)^2+B)*(p x*q y) := by
  have he : (m:ℝ) ≤ (B:ℝ)*J := by exact_mod_cast (show m ≤ B*J by omega)
  have hz : 0 < (B:ℝ)*J := by positivity
  let w := ((B:ℝ)*J)⁻¹ • (u+v)
  have h₁ : row w = p := by
    funext x
    simp only [w,row,Pi.smul_apply,smul_eq_mul,← mul_sum]
    rw [← row,hr,inv_mul_cancel_left₀ hz.ne']
  have h₂ : col w = q := by
    funext y
    simp only [w,col,Pi.smul_apply,smul_eq_mul,← mul_sum]
    rw [← col,hc,inv_mul_cancel_left₀ hz.ne']
  refine ⟨fun x y => mul_nonneg (inv_nonneg.mpr hz.le)
    (add_nonneg (h.pos x y) (hv x y)),?_,h₁,h₂,?_⟩
  · rw [← mass_row,h₁,hp.one]
  intro x y
  apply (inv_mul_le_iff₀ hz).mpr
  have hh := (h.bound x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg J))
      (sq_nonneg _)) (mul_nonneg (hp.pos x) (hq.pos y)))
  exact (add_le_add hh (hd x y)).trans_eq (by ring)

end LogRank.Coupling
