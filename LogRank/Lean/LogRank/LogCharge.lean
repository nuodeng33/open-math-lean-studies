module

public import LogRank.LogChange

/-! The price of a marginal change is controlled by twice the
relative entropy plus two nats, independently of its support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open LogRank.Positive Finset

variable {X Y : Type} [Fintype X] [Fintype Y] {u : X → ℝ} {v : Y → ℝ}

theorem charge_le {x : ℝ} (hx : 0 ≤ x) :
    x*logCharge x ≤ 2*(x*Real.log x + 1) := by
  rcases hx.eq_or_lt with he|he
  · rw [← he]; norm_num
  have ht := Real.log_le_sub_one_of_pos (div_pos (show 0 < 1+x by positivity) he)
  rw [Real.log_div (by positivity) he.ne'] at ht
  have hz := mul_le_mul_of_nonneg_left ht hx
  rw [mul_sub x (_ / x),mul_div_cancel₀ _ he.ne'] at hz
  unfold logCharge
  linarith only [hz]

theorem Law.charge [Nonempty X] (h : Law u) :
    (∑ i, u i*logCharge (u i)) ≤ 2*(div u+1)*Fintype.card X := by
  apply (sum_le_sum (s := univ) fun i _ => charge_le (h.pos i)).trans_eq
  unfold div
  rw [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
    mul_assoc,add_mul,div_mul_cancel₀ _ (by positivity),one_mul]

theorem mass_pair (hu : Law u) (hv : Law v) : mass (pair u v) = area X Y := by
  rw [pair_mass,hu.total,hv.total]
  rfl

theorem price_total [Nonempty X] [Nonempty Y] (hu : Law u) (hv : Law v) (L : ℝ) :
    mass (fun x y => u x*v y*(L+logCharge (u x)+logCharge (v y))) ≤
      (L+2*(div u+div v+2))*area X Y := by
  have he : (fun x y => u x*v y*(L+logCharge (u x)+logCharge (v y))) =
      L • pair u v + pair (fun x => u x*logCharge (u x)) v +
        pair u (fun y => v y*logCharge (v y)) := by
    funext x y
    simp only [pair,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,mass,box_add,box_add,← mass,← mass,← mass,pair_mass,pair_mass,hu.total,hv.total]
  have hs : mass (L • pair u v) = L * area X Y := by
    rw [← mass_pair hu hv]
    simp only [mass,box,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [hs]
  unfold area
  linarith only [mul_le_mul_of_nonneg_right hu.charge (Nat.cast_nonneg (α := ℝ) (Fintype.card Y)),
    mul_le_mul_of_nonneg_left hv.charge (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]

end LogRank.Signal
