import O4V2CertLink
namespace MAIS.O4.V2.Cert
noncomputable section
open Set Slice
variable {b : ℝ} (hb : b ∈ Icc (0:ℝ) (1/2)) (hn : Pencil.N b = 0)

include hb hn in
theorem anchor : 75658988436/1000000000000 ≤ A b ∧
    -(6339164513/1000000000000) ≤ κ0 b ∧ κ0 b ≤ -(6339164512/1000000000000) := by
  obtain ⟨bl,bu⟩ := Pencil.narrow hb hn
  have ll := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 18376372985439/1000000000000000) bl.le
  have uu := pow_le_pow_left₀ hb.1 bu.le
  have hc : 12917348875313/1000000000000000 ≤ -dC b ∧ -dC b ≤ 12917348875314/1000000000000000 := by
    unfold dC
    constructor
    · linarith only [ll 5,ll 4,uu 2,bl]
    · linarith only [uu 5,uu 4,ll 2,bu]
  have hh : 13075409329478/1000000000000000 ≤ -dH b ∧ -dH b ≤ 13075409329480/1000000000000000 := by
    unfold dH
    constructor
    · linarith only [uu 5,ll 4,ll 3,ll 2,bl]
    · linarith only [ll 5,uu 4,uu 3,uu 2,bu]
  obtain ⟨⟨cl,cu⟩,hl,hu⟩ := Pencil.bracket hb hn
  have hpos : 0 < Pencil.H b := by linarith only [hl]
  let r := Pencil.C b / Pencil.H b
  have rl : 1067522290671177/1000000000000000 ≤ r := (le_div_iff₀ hpos).mpr (by linarith only [hu,cl])
  have ru : r ≤ 1067522290671225/1000000000000000 := (div_le_iff₀ hpos).mpr (by linarith only [hl,cu])
  have hr : 0 ≤ r := by linarith only [rl]
  have xc := mul_le_mul_of_nonneg_left hc.1 hr
  have yc := mul_le_mul_of_nonneg_left hc.2 hr
  have xh := mul_le_mul_of_nonneg_left hh.1 (sq_nonneg r)
  have yh := mul_le_mul_of_nonneg_left hh.2 (sq_nonneg r)
  refine ⟨?_,?_,?_⟩
  · apply (le_div_iff₀ hpos).mpr
    linarith only [hu,pow_le_pow_left₀
      (by norm_num : (0:ℝ) ≤ 70873450697210/1000000000000000) cl.le 2]
  · change -(6339164513/1000000000000) ≤ r*dC b - r^2*dH b/2
    linarith only [yc,xh,ru,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1067522290671177/1000000000000000) rl 2]
  · change r*dC b - r^2*dH b/2 ≤ -(6339164512/1000000000000)
    linarith only [xc,yh,rl,pow_le_pow_left₀ hr ru 2]



theorem exact_target {a k y z : ℝ} (i j : Bool) :
    (1000000000000 * den y z) * Tgt a k (mag i y) (mag j z) =
      1000000000000 * (a - 2*k) + 4000000000000 * a * (y^2+z^2) +
      16000000000000 * (a + 2*k) * (y^2*z^2) := by
  have h₁ : mag i y ^ 2 = y ^ 2 := by cases i <;> simp [mag]
  have h₂ : mag j z ^ 2 = z ^ 2 := by cases j <;> simp [mag]
  unfold Tgt pot den
  rw [h₁,h₂]
  field_simp
  ring

include hb hn in
theorem bound_target (i j : Bool) (y z : ℝ) :
    lower y z ≤ (1000000000000 * den y z) * Tgt (A b) (κ0 b) (mag i y) (mag j z) := by
  obtain ⟨ha,hl,hu⟩ := anchor hb hn
  rw [exact_target]
  unfold lower
  refine add_le_add (add_le_add ?_ (mul_le_mul_of_nonneg_right ?_ (by positivity))) 
    (mul_le_mul_of_nonneg_right ?_ (by positivity)) <;> linarith only [ha,hl,hu]

include hb hn in
theorem packed {y z t : ℝ} {i j : Bool} (hy : 0 < y) (hz : 0 < z)
    (hs : score i j 1 y z (relu (0-t)) (relu (y-t)) (relu (z-t)) (relu (y+z-t))
      (relu (1-t)) (relu (1+y-t)) (relu (1+z-t)) (relu (1+y+z-t))) :
    let u := mag i y
    let v := mag j z
    let w := off i j y z t
    crossScore u v w ^ 2 ≤ Tgt (A b) (κ0 b) u v * sqScore u v w := by
  have hd : 0 < 1000000000000 * den y z := by unfold den; positivity
  have hl : 0 < lower y z := by unfold lower; positivity
  have h := scoreClear hy hz hs
  dsimp only at h ⊢
  have nn : 0 ≤ sqScore (mag i y) (mag j z) (off i j y z t) := by
    apply le_of_mul_le_mul_left _ hl
    rw [mul_zero]
    exact (mul_nonneg hd.le (sq_nonneg _)).trans h
  apply le_of_mul_le_mul_left _ hd
  rw [← mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_right (bound_target hb hn i j y z) nn)

#print axioms packed
end
end MAIS.O4.V2.Cert

