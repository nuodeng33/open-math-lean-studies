import KSFinalQuarticField

namespace KSFinal
noncomputable section
namespace Quartic


/-- Coefficients for one unit frame in the fixed quartic field. -/
structure Parameters (d : ℚ) where
  a : ℚ
  b : ℚ
  c : ℚ
  e : ℚ
  normA : a*a - (2*d+9)*b*b = 1
  normC : c*c - 11*e*e = 1
  abc : 0 < a*b*c*e
  separated : ∀ r : ℚ, r=d ∨ r=1 → (b*c)^2*r - (a*e)^2 ≠ 0
  dominates : 16 * (4*d+45) * (b*e)^2 < (a*c)^2

def step (d : ℚ) := (100 + d⁻¹ + (2*d+9))⁻¹

theorem small_step {d : ℚ} (hd : 0 < d) :
    let h := step d
    0<h ∧ h<1/100 ∧ h<d ∧ (2*d+9)*h<1 := by
  let M := 100 + d⁻¹ + (2*d+9)
  have hp : 0 < d⁻¹ := inv_pos.mpr hd
  have hm : 0 < M := by unfold M;positivity
  change 0 < M⁻¹ ∧ M⁻¹ < 1/100 ∧ M⁻¹ < d ∧ (2*d+9)*M⁻¹ < 1
  refine ⟨inv_pos.mpr hm,?_,?_,?_⟩
  · rw [one_div,inv_lt_inv₀ hm (by norm_num)]
    unfold M
    linarith
  · rw [inv_lt_comm₀ hm hd]
    unfold M
    linarith
  · rw [← div_eq_mul_inv,div_lt_one hm]
    unfold M
    linarith

theorem unit_pair (u h : ℚ) (hu : 0 < u) (hh : 0 < h) (h1 : u*h^2 < 1/4) :
    let a := (1+u*h^2)/(1-u*h^2)
    let b := (2*h)/(1-u*h^2)
    a*a-u*b*b=1 ∧ 1≤a ∧ a≤2 ∧ 2*h≤b ∧ b≤3*h := by
  dsimp only
  have hn : 0 < 1-u*h^2 := by linarith
  have hp : 0 ≤ u*h^2 := by positivity
  refine ⟨?_,?_,?_,?_,?_⟩
  · field_simp
    ring
  · rw [le_div_iff₀ hn]
    linarith
  · rw [div_le_iff₀ hn]
    linarith
  · rw [le_div_iff₀ hn]
    linarith [mul_nonneg hh.le hp]
  · rw [div_le_iff₀ hn]
    linarith [mul_lt_mul_of_pos_left h1 hh]

def canonical {d : ℚ} (hd : 0 < d) : Parameters d := by
  let h := step d
  have h0 : 0<h ∧ h<1/100 ∧ h<d ∧ (2*d+9)*h<1 := small_step hd
  obtain ⟨hp,hh,hg,hu⟩ := h0
  let S := 2*d+9
  have hs : 0 < S := by unfold S;linarith
  have hh2 : h^2 < 1/100 := by nlinarith
  have hh4 : (h^2)^2 < (1/100:ℚ)^2 := by nlinarith [sq_nonneg (h^2)]
  have hu2 : S*h^2 < h := by
    unfold S
    linarith [mul_lt_mul_of_pos_right hu hp]
  let a := (1+S*h^2)/(1-S*h^2)
  let b := (2*h)/(1-S*h^2)
  let c := (1+11*(h^2)^2)/(1-11*(h^2)^2)
  let e := (2*h^2)/(1-11*(h^2)^2)
  have ha : a*a-S*b*b=1 ∧ 1≤a ∧ a≤2 ∧ 2*h≤b ∧ b≤3*h :=
    unit_pair _ _ hs hp (by linarith)
  have hc : c*c-11*e*e=1 ∧ 1≤c ∧ c≤2 ∧ 2*h^2≤e ∧ e≤3*h^2 :=
    unit_pair 11 _ (by norm_num) (by positivity : 0 < h^2) (by linarith)
  obtain ⟨na,ha,ha',hb,hb'⟩ := ha
  obtain ⟨nc,hc,hc',he,he'⟩ := hc
  have hap : 0 < a := by linarith
  have hcp : 0 < c := by linarith
  have hbp : 0 < b := by linarith
  have hep : 0 < e := by nlinarith
  refine ⟨a,b,c,e,na,nc,by positivity,?_,?_⟩
  · intro r hr
    have h0 : 9*h^2 < r := by rcases hr with rfl|rfl <;> nlinarith
    have h1 : 2*h ≤ b*c := by nlinarith
    have h2 : a*e ≤ 6*h^2 := by nlinarith
    apply sub_ne_zero.mpr
    apply ne_of_gt
    calc
      (a*e)^2 ≤ (6*h^2)^2 := pow_le_pow_left₀ (by positivity) h2 _
      _ = (2*h)^2*(9*h^2) := by ring
      _ < (2*h)^2*r := mul_lt_mul_of_pos_left h0 (by positivity)
      _ ≤ (b*c)^2*r := by
        have : 0 ≤ r := by nlinarith
        gcongr
  · have hbe : b*e ≤ 3*h*(3*h^2) := by gcongr
    have hca : 1 ≤ (a*c)^2 := by nlinarith [show 1 ≤ a*c by nlinarith]
    have hS : (4*d+45)*h^2 < 1 := by
      have haux : 4*d+45 ≤ 5*S := by unfold S;linarith
      linarith [mul_le_mul_of_nonneg_right haux (sq_nonneg h)]
    calc
      _ ≤ 16 * (4*d+45) * (3*h*(3*h^2))^2 := by gcongr
      _ = 1296 * ((4*d+45)*h^2) * (h^2)^2 := by ring
      _ ≤ 1296 * 1 * (1/100)^2 := by gcongr
      _ < 1 := by norm_num
      _ ≤ _ := hca

theorem parameters_exist {d : ℚ} (hd : 0 < d) : Nonempty (Parameters d) :=
  ⟨canonical hd⟩

end Quartic
end
end KSFinal
