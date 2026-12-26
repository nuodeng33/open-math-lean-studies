module

public import WideWeightedActivation.Integral

@[expose] public section
namespace MultiplicationBudget.WideWeightedActivation
open Real Finset WidePhasePacking
noncomputable section

def cStar : ℝ := (1-Real.cos (π*tau))/2

lemma cStar_lower : ((2:ℝ)^48)⁻¹ ≤ cStar := by
  have ht : 0 ≤ tau := by rw [tau_value]; norm_num
  have ht' : tau ≤ 1 := by rw [tau_value]; norm_num
  have hx : 0 ≤ π*tau/2 := by positivity
  have hy : |π*tau/2| ≤ π/2 := by
    rw [abs_of_nonneg hx]
    nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr ht')]
  have h := Real.mul_abs_le_abs_sin hy
  rw [abs_of_nonneg hx] at h
  have h0 : 2/π*(π*tau/2) = tau := by field_simp
  rw [h0] at h
  have hc : cStar = (Real.sin (π*tau/2))^2 := by
    unfold cStar
    calc
      _ = (1-Real.cos (2*(π*tau/2)))/2 := congrArg (fun a : ℝ => (1-Real.cos a)/2) (by ring)
      _ = _ := by rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq (π*tau/2)]
  rw [hc,show ((2:ℝ)^48)⁻¹ = tau^2 by norm_num [tau]]
  simpa only [sq_abs] using pow_le_pow_left₀ ht h 2

lemma cStar_nonneg : 0 ≤ cStar := by unfold cStar; linarith [Real.cos_le_one (π*tau)]

/-- On the circle, a failed radius-tau test around theta and a true phase
center alpha within tau/2 in turns costs at least 1-cos(pi*tau). -/
lemma rejected_loss {theta alpha u : ℝ} (hcenter : ∃ m : ℤ, |alpha-theta-(m:ℝ)| ≤ tau/2)
    (hbad : ¬near theta u) : 2*cStar ≤ 1-Real.cos (2*π*(u-alpha)) := by
  obtain ⟨m,hm⟩ := hcenter
  let n : ℤ := ⌊u-alpha+1/2⌋
  let d : ℝ := u-alpha-(n:ℝ)
  have hlo := Int.floor_le (u-alpha+1/2)
  have hhi := Int.lt_floor_add_one (u-alpha+1/2)
  have hsmall : |d| ≤ 1/2 := abs_le.mpr ⟨by dsimp [d,n]; linarith,by dsimp [d,n]; linarith⟩
  have hlarge : tau/2 ≤ |d| := by
    by_contra hn
    apply hbad
    refine ⟨n+m,?_⟩
    have hn' := abs_le.mp (le_of_lt (lt_of_not_ge hn))
    have hm' := abs_le.mp hm
    push_cast
    apply abs_le.mpr
    dsimp [d] at hn'
    exact ⟨by linarith [hn'.1,hm'.1],by linarith [hn'.2,hm'.2]⟩
  have hcos : Real.cos (2*π*(u-alpha)) = Real.cos (2*π*|d|) := by
    rw [show 2*π*(u-alpha) = 2*π*d+(n:ℝ)*(2*π) by dsimp [d]; ring,
      Real.cos_add_int_mul_two_pi,← Real.cos_abs (2*π*d),abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*π)]
  have hl : π*tau ≤ 2*π*|d| := by nlinarith [mul_le_mul_of_nonneg_left hlarge pi_pos.le]
  have hu : 2*π*|d| ≤ π := by nlinarith [mul_le_mul_of_nonneg_left hsmall pi_pos.le]
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (by rw [tau_value]; positivity : 0 ≤ π*tau) hu hl
  rw [hcos]
  unfold cStar
  linarith

/-- The exact mesh of 2^24 turn centers. -/
abbrev Mesh := Fin (2^24)
def center (i : Mesh) : ℝ := (i.val:ℝ)/16777216

lemma mesh (alpha : ℝ) : ∃ i : Mesh, ∃ m : ℤ, |alpha-center i-(m:ℝ)| ≤ tau/2 := by
  let n : ℤ := ⌊alpha*16777216+1/2⌋
  let d : ℤ := n % 16777216
  let m : ℤ := n / 16777216
  have hd0 : 0 ≤ d := Int.emod_nonneg _ (by norm_num)
  have hd1 : d < 16777216 := Int.emod_lt_of_pos _ (by norm_num)
  let i : Mesh := ⟨d.toNat, by norm_num; omega⟩
  have hi : (i.val:ℝ) = (d:ℝ) := by
    have h := Int.toNat_of_nonneg hd0
    exact_mod_cast h
  have he : d + 16777216*m = n := Int.emod_add_mul_ediv _ _
  have he' : (d:ℝ)+16777216*(m:ℝ) = (n:ℝ) := by exact_mod_cast he
  have hlo := Int.floor_le (alpha*16777216+1/2)
  have hhi := Int.lt_floor_add_one (alpha*16777216+1/2)
  change (n:ℝ) ≤ alpha*16777216+1/2 at hlo
  change alpha*16777216+1/2 < (n:ℝ)+1 at hhi
  refine ⟨i,m,?_⟩
  rw [center,hi,tau_value]
  apply abs_le.mpr
  constructor <;> linarith

end
end MultiplicationBudget.WideWeightedActivation
