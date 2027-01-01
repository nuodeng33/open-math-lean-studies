module

public import LogRank.RolloverLeading

/-! Choose integer parameters from the price, absorbing small values into one constant. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Willow

open Real Filter Refine
variable {a b : ℕ}

/-- A smooth domain shift for both logarithmic parameters. -/
def shift (x : ℝ) := 2 + log (x+1)
def profile (x : ℝ) := √(shift x * log (shift x))

theorem shift_ge {x : ℝ} (hx : 0 ≤ x) : 1 ≤ shift x :=
  (by norm_num : (1:ℝ) ≤ 2).trans
    (le_add_of_nonneg_right (log_nonneg (le_add_of_nonneg_left hx)))

theorem profile_mono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : profile x ≤ profile y := by
  have h₁ := zero_lt_one.trans_le (shift_ge hx)
  have h₂ : shift x ≤ shift y :=
    add_le_add_right (log_le_log (by positivity) (add_le_add_left h 1)) 2
  exact sqrt_le_sqrt (mul_le_mul h₂ (log_le_log h₁ h₂)
    (log_nonneg (shift_ge hx)) (h₁.le.trans h₂))

private theorem late (ha : 4 ≤ a) (hb : 1 ≤ b) (m : ℕ) :
    ∀ᶠ r : ℕ in atTop, ∃ p s B, m ≤ p ∧ Parameters p s B ∧ r+1 ≤ B^(a*p) ∧
      log ((B:ℝ)^b+1) ≤ (b:ℝ)/√(2*(a:ℝ))*profile r := by
  have hh : Tendsto (fun r : ℕ => log ((r:ℝ)+1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun r : ℕ => le_add_of_nonneg_right (a := (r:ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop)
  filter_upwards [hh.eventually (eventually_ge_atTop (exp (exp 129))),
    hh.eventually (eventually_ge_atTop 12000000),
    eventually_ge_atTop (Rollover.power a (max 40 m))] with r hr hj hc
  let J := 2+log ((r:ℝ)+1)
  have hj' : 12000000 ≤ J := hj.trans (le_add_of_nonneg_left (by norm_num))
  obtain ⟨k,s,B,hk,h,he,hcost⟩ := Rollover.params ha hb (le_max_left _ _) hc hj'
  refine ⟨k,s,B,(le_max_right _ _).trans hk,h,he,?_⟩
  have hJ : 1 ≤ J := by linarith only [hj']
  have hpos : 0 < 1 + log J := by have := log_nonneg hJ; positivity
  have h₀ := zero_lt_one.trans_le hJ
  have hu : 129 ≤ log (1+log J) := (le_log_iff_exp_le hpos).mpr
    (le_add_of_nonneg_of_le zero_le_one ((le_log_iff_exp_le h₀).mpr
      (hr.trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)))))
  apply ((log_le_iff_le_exp (by positivity)).mpr hcost).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sqrt_le_sqrt
  apply mul_le_mul_of_nonneg_left _ h₀.le
  change Refine.All.shape J ≤ log J
  rw [Refine.All.shape,log_div h₀.ne' hpos.ne']
  linarith only [hu]

theorem digits (ha : 4 ≤ a) (hb : 1 ≤ b) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 0 ≤ x →
      ∃ p s B, m ≤ p ∧ Parameters p s B ∧ x ≤ (B:ℝ)^(a*p) ∧
        log ((B:ℝ)^b+1) ≤ C + (b:ℝ)/√(2*(a:ℝ))*profile x := by
  obtain ⟨r,hr⟩ := eventually_atTop.1 (late ha hb m)
  refine ⟨(b:ℝ)/√(2*(a:ℝ))*profile r,by unfold profile;positivity,?_⟩
  intro x hx
  let k := ⌊x⌋₊
  obtain ⟨p,s,B,hp,h,he,hc⟩ := hr (max r k) (le_max_left _ _)
  refine ⟨p,s,B,hp,h,?_,hc.trans ?_⟩
  · have hl : x < (k:ℝ)+1 := Nat.lt_floor_add_one x
    exact hl.le.trans (by exact_mod_cast
      ((Nat.add_le_add_right (le_max_right r k) 1).trans he))
  rcases le_total k r with hu|hu
  · rw [max_eq_left hu]
    exact le_add_of_nonneg_right (by unfold profile;positivity)
  rw [max_eq_right hu]
  exact (mul_le_mul_of_nonneg_left (profile_mono (Nat.cast_nonneg k) (Nat.floor_le hx))
    (by positivity : 0 ≤ (b:ℝ)/√(2*(a:ℝ)))).trans
      (le_add_of_nonneg_left (by unfold profile;positivity))

end LogRank.Willow
