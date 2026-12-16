import O4V2Curves
/-! # One-variable remainders at the exact stationary root -/
open Set
namespace MAIS.O4.V2.Center
noncomputable section
open Slice

variable {w b p : ℝ} (hw : Bias w) (hb : Bias b)

include hw hb in
theorem tangents :
    Pencil.H b + deriv Pencil.H b * (w-b) + (16/25)*(w-b)^2 ≤ Pencil.H w ∧
    Pencil.C w ≤ Pencil.C b + deriv Pencil.C b * (w-b) + (1/50)*(w-b)^2 := by
  rw [Pencil.dH,Pencil.dC]
  have hw0 : 0 ≤ w := by linarith only [hw.1]
  have hb0 : 0 ≤ b := by linarith only [hb.1]
  have hm : w^3 + 2*b*w^2 + 3*b^2*w + 4*b^3 ≤ 1/1000 := by
    calc
      _ ≤ (1/40:ℝ)^3 + 2*(1/40)*(1/40)^2 + 3*(1/40)^2*(1/40) + 4*(1/40)^3 := by
        gcongr <;> first | exact hw.2 | exact hb.2
      _ ≤ _ := by norm_num
  have hk : w^2 + 2*b*w + 3*b^2 ≤ 1/100 := by
    calc
      _ ≤ (1/40:ℝ)^2 + 2*(1/40)*(1/40) + 3*(1/40)^2 := by
        gcongr <;> first | exact hw.2 | exact hb.2
      _ ≤ _ := by norm_num
  have h₁ := mul_le_mul_of_nonneg_right hm (sq_nonneg (w-b))
  have h₂ := mul_le_mul_of_nonneg_right hk (sq_nonneg (w-b))
  have h₃ := mul_nonneg (show 0 ≤ w+2*b by positivity) (sq_nonneg (w-b))
  unfold Pencil.H Pencil.C
  constructor <;> linarith only [h₁,h₂,h₃,sq_nonneg (w-b)]

def Scale (p : ℝ) := 1067/1000 ≤ p ∧ p ≤ 1068/1000
def jC (w b : ℝ) :=
  -(w^4+b*w^3+b^2*w^2+b^3*w+b^4)/960 - (w^3+b*w^2+b^2*w+b^3)/128 +
  (w+b)/64 - 19/1536
def jH (w b : ℝ) :=
  (w^4+b*w^3+b^2*w^2+b^3*w+b^4)/480 - (w^3+b*w^2+b^2*w+b^3)/64 -
    3*(w^2+b*w+b^2)/16 - (w+b)/32 - 29/768

include hw hb in
theorem secants (hp : Scale p) :
    |p^2 * (dH w - dH b) - 2*p*(dC w-dC b)| ≤ 3/100 * |w-b| := by
  have h1 : dH w-dH b = (w-b)*jH w b := by unfold dH jH; ring
  have h2 : dC w-dC b = (w-b)*jC w b := by unfold dC jC; ring
  rw [h1,h2,show p^2*((w-b)*jH w b)-2*p*((w-b)*jC w b) =
      (p^2*jH w b-2*p*jC w b)*(w-b) by ring,abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hw0 : 0 ≤ w := by linarith only [hw.1]
  have hb0 : 0 ≤ b := by linarith only [hb.1]
  have h4 : 0 ≤ w^4+b*w^3+b^2*w^2+b^3*w+b^4 ∧ w^4+b*w^3+b^2*w^2+b^3*w+b^4 ≤ 1/1000 := by
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (1/40:ℝ)^4+(1/40)*(1/40)^3+(1/40)^2*(1/40)^2+(1/40)^3*(1/40)+(1/40)^4 := by
        gcongr <;> first | exact hw.2 | exact hb.2
      _ ≤ _ := by norm_num
  have h3 : 0 ≤ w^3+b*w^2+b^2*w+b^3 ∧ w^3+b*w^2+b^2*w+b^3 ≤ 1/1000 := by
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (1/40:ℝ)^3+(1/40)*(1/40)^2+(1/40)^2*(1/40)+(1/40)^3 := by
        gcongr <;> first | exact hw.2 | exact hb.2
      _ ≤ _ := by norm_num
  have hsq : 0 ≤ w^2+b*w+b^2 ∧ w^2+b*w+b^2 ≤ 1/500 := by
    refine ⟨by positivity,?_⟩
    calc
      _ ≤ (1/40:ℝ)^2+(1/40)*(1/40)+(1/40)^2 := by gcongr <;> first | exact hw.2 | exact hb.2
      _ ≤ _ := by norm_num
  have j1 : 11/1000 ≤ -jC w b ∧ -jC w b ≤ 13/1000 := by
    unfold jC
    constructor <;> linarith only [h3.1,h3.2,h4.1,h4.2,hw.2,hb.2,hw0,hb0]
  have j2 : 37/1000 ≤ -jH w b ∧ -jH w b ≤ 41/1000 := by
    unfold jH
    constructor <;> linarith only [h3.1,h3.2,h4.1,h4.2,hsq.1,hsq.2,hw.2,hb.2,hw0,hb0]
  have hp0 : 0 ≤ p := by linarith only [hp.1]
  have pl := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1067/1000) hp.1 2
  have pu := pow_le_pow_left₀ hp0 hp.2 2
  rw [abs_le]
  constructor <;> linarith only [pl,pu,hp.1,hp.2,
    mul_le_mul_of_nonneg_left j1.1 hp0,mul_le_mul_of_nonneg_left j1.2 hp0,
    mul_le_mul_of_nonneg_left j2.1 (sq_nonneg p),mul_le_mul_of_nonneg_left j2.2 (sq_nonneg p)]

include hw in
theorem deriv_box :
    -(134/10000) ≤ dH w ∧ dH w ≤ -(128/10000) ∧
    -(131/10000) ≤ dC w ∧ dC w ≤ -(128/10000) := by
  have hw0 : 0 ≤ w := by linarith only [hw.1]
  have hi := pow_le_pow_left₀ hw0 hw.2
  have lo := pow_nonneg hw0
  unfold dH dC
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [lo 2,lo 3,lo 4,lo 5,hi 2,hi 3,hi 4,hi 5,hw.1,hw.2]

include hw in
theorem value_box :
    0 ≤ deriv Pencil.H w ∧ deriv Pencil.H w ≤ 1/4 ∧
    1/10 ≤ deriv Pencil.C w ∧ deriv Pencil.C w ≤ 3/20 := by
  have hw0 : 0 ≤ w := by linarith only [hw.1]
  have hi := pow_le_pow_left₀ hw0 hw.2
  have lo := pow_nonneg hw0
  rw [Pencil.dH,Pencil.dC]
  refine ⟨?_,?_,?_,?_⟩ <;>
    linarith only [lo 2,lo 3,lo 4,hi 2,hi 3,hi 4,hw.1,hw.2]

#print axioms tangents
#print axioms secants
#print axioms deriv_box
end
end MAIS.O4.V2.Center

