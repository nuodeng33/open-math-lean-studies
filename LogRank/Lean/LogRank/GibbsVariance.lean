module

public import LogRank.GibbsField

/-! Bounding the one-sided variance of the error rates after the
change of measure. The bound is proportional to the original error,
even when that error is tiny. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open LogRank.Positive Finset SparsePhase
variable {X Y : Type} [Fintype X] [Fintype Y]
    {W : X → Y → ℝ} {p : X → ℝ} {q : Y → ℝ}

def variation (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :=
  avg (fun i => p i * field W q i ^ 2) - (expectation W p q)^2

omit [Fintype X] in
theorem field_bounds [Nonempty Y] (hq : Law q) (f : X → Y → Bool) (b : Bool) (x : X) :
    field (bad f b) q x ∈ Set.Icc (0:ℝ) 1 := by
  unfold field avg
  have hx y : 0 ≤ q y*bad f b x y ∧ q y*bad f b x y ≤ q y := by
    rw [bad,entry]
    split <;> simp [hq.pos y]
  exact ⟨div_nonneg (sum_nonneg fun i _ => (hx i).1) (by positivity),
    (div_le_one (by positivity)).mpr
      ((sum_le_sum (s := univ) fun i _ => (hx i).2).trans_eq hq.total)⟩

theorem var_point {x y s : ℝ} (hx : 0 ≤ x) (hy : y ∈ Set.Icc (0:ℝ) 1) (hs : 0 ≤ s) :
    x*y*(s-Real.log x) ≤ x*s+1 := by
  have hm := mul_le_mul_of_nonneg_right (entropy_lb hx) hy.1
  have he := mul_nonneg (mul_nonneg hx hs) (sub_nonneg.mpr hy.2)
  linarith only [hm,he,mul_nonneg hx hy.1,hy.2]

theorem Opt.variation_bound [Nonempty X] [Nonempty Y] {f : X → Y → Bool}
    {b : Bool} {e : ℝ} {a : ℕ} (h : Opt (gain f b e a) p q) (he : 0 < e) :
    (a:ℝ) * variation (bad f b) p q ≤ 8*e*(div p+1) := by
  let E := bad f b
  let Z := expectation E p q
  let R x := field E q x
  have hh (x : X) : (a:ℝ)*(p x * R x^2 - Z*(p x*R x)) ≤ 8*e*(p x*div p+1) := by
    rw [show p x*R x^2-Z*(p x*R x) = p x*R x*(R x-Z) by ring]
    calc
      _ = p x*R x*((a:ℝ)*(R x-Z)) := by ring
      _ = 8*e*(p x*R x*(div p-Real.log (p x))) := by
        rw [show (a:ℝ)*(R x-Z) = 8*e*(div p-Real.log (p x)) from h.row_identity he _]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (var_point (h.left.pos _) (field_bounds h.right f b _) h.left.div_nonneg) (by positivity)
  have ht := sum_le_sum (s := univ) (fun x _ => hh x)
  rw [← mul_sum,← mul_sum,sum_sub_distrib,← mul_sum,sum_add_distrib,
    ← sum_mul,h.left.total,sum_const,card_univ,nsmul_eq_mul,mul_one] at ht
  have hz : ∑ i, p i*R i = Z*Fintype.card X := by
    apply (div_eq_iff (by positivity : (Fintype.card X:ℝ) ≠ 0)).mp
    exact (expectation_field E p q).symm
  rw [hz] at ht
  change (a:ℝ)*((∑ i, p i*R i^2)/Fintype.card X-Z^2) ≤ _
  field_simp
  linarith only [ht]

end LogRank.Signal
