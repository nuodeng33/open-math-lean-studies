module

public import LogRank.PhotonSpectrum
public import LogRank.PhotonScalar

/-! A trace comparison with a common failure outcome suffices for relative entropy
monotonicity. The output matrices may have trace strictly below one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Matrix Real StatePick

variable {I J : Type} [Fintype I] [Fintype J]
variable {A B D : Matrix I I ℝ} {E G K : Matrix J J ℝ}
variable {F : Matrix J J ℝ → ℝ → Matrix I I ℝ} {p : ℝ}

structure Observation (F : Matrix J J ℝ → ℝ → Matrix I I ℝ)
    (A : Matrix I I ℝ) (E : Matrix J J ℝ) : Prop where
  first : ∀ H a, (A * F H a).trace = (E * H).trace + (1-E.trace)*a
  left : ∀ H a, (A * ((F H a)ᵀ * F H a)).trace ≤
    (E * (Hᵀ * H)).trace + (1-E.trace)*a^2
  right : ∀ H a, (A * (F H a * (F H a)ᵀ)).trace ≤
    (E * (H * Hᵀ)).trace + (1-E.trace)*a^2

private def extra {T : Type} (f : T → ℝ) (s : ℝ) : Option T → ℝ
  | none => s
  | some i => f i

private theorem extra_square (s t : ℝ) :
    s^2 / (s + t*s) = s * (1/(1+t)) := by
  by_cases h : s = 0
  · simp [h]
  rw [show s + t*s = (1+t)*s by ring, sq, mul_div_mul_right _ _ h,
    one_div, div_eq_mul_inv]

private theorem extra_log (s : ℝ) : s * log (s / s) = 0 := by
  by_cases h : s = 0
  · rw [h, zero_mul]
  rw [div_self h, log_one, mul_zero]

theorem Observation.dpi (f : Observation F A E) (g : Observation F B G)
    (V : View A) (W : View B) (U : View E) (T : View G) (ha : A.trace = 1)
    (he : E.trace ≤ 1) (heq : G.trace = E.trace)
    (hab : ∃ c : ℝ, (c • B - A).PosSemidef)
    (heg : ∃ c : ℝ, (c • G - E).PosSemidef) :
    U.val - (E * logOp T).trace ≤ V.val - (A * logOp W).trace := by
  let s := 1-E.trace
  have hs : 0 ≤ s := sub_nonneg.mpr he
  have hn (z : Option (J × J)) : 0 ≤ extra (lhs U T) s z := by
    cases z with
    | none => exact hs
    | some z => exact lhs_nn U T z
  have hm (z : Option (J × J)) : 0 ≤ extra (rhs U T) s z := by
    cases z with
    | none => exact hs
    | some z => exact rhs_nn U T z
  have hp (z : Option (J × J)) :
      0 < extra (lhs U T) s z → 0 < extra (rhs U T) s z := by
    cases z with
    | none => exact fun h => h
    | some z => exact support U T heg z
  have hsum : ∑ z, extra (lhs U T) s z = 1 := by
    rw [Fintype.sum_option]
    simp only [extra, sum_lhs, s]
    ring
  have hx (t : ℝ) (ht : 0 < t) :
      (∑ z, (extra (lhs U T) s z)^2 /
        (extra (rhs U T) s z + t * extra (lhs U T) s z)) ≤
        ∑ z, (lhs V W z)^2 / (rhs V W z + t * lhs V W z) := by
    let a := 1/(1+t)
    obtain ⟨H,hH⟩ := variational_max U T t ht
    have hy : (1+t)*a = 1 := mul_one_div_cancel (by positivity)
    have hz : s*a = 2*(s*a)-s*a^2-t*(s*a^2) := by
      linear_combination s*a * hy
    rw [Fintype.sum_option]
    simp only [extra, extra_square, ← hH]
    apply le_trans _ (variational V W (F H a) t ht)
    have hl := g.left H a
    rw [heq] at hl
    rw [f.first]
    change s*a + _ ≤ _
    dsimp only [s] at hz ⊢
    linarith only [hl, hz, mul_le_mul_of_nonneg_left (f.right H a) ht.le]
  have hc := scalar (lhs V W) (rhs V W) (extra (lhs U T) s) (extra (rhs U T) s)
    (lhs_nn V W) (rhs_nn V W) hn hm ((sum_lhs V W).trans ha) hsum (support V W hab) hp hx
  rw [Fintype.sum_option] at hc
  simpa only [extra, extra_log, zero_add, cross_log U T heg, cross_log V W hab] using hc

end LogRank.Photon
