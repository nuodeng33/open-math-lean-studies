import DyadOmit

noncomputable section
namespace Dyad
variable {G H : Type} [AddCommGroup G] [AddCommGroup H]

def unitPath (n : ℕ) : Phase := ((1 / 2^(n+1) : ℚ) : Phase)

theorem starts : unitPath 0 = half := by simp [unitPath,half]

theorem unitChain : Chain unitPath := by
  constructor
  · rw [starts,doubleHalf]
  · intro n
    unfold unitPath
    rw [←AddCircle.coe_nsmul,two_smul,pow_succ (2:ℚ) (n+1)]
    congr 1
    field_simp
    ring

def Within (r : ℚ) (p q : Phase) := ∃ t : ℚ, (t : Phase) = p-q ∧ |t| ≤ r

theorem tightHalf {r : ℚ} : Within r 0 half ↔ (1:ℚ)/2 ≤ r := by
  have hu : (-(half:Phase)) = half := by
    have g := doubleHalf
    rw [two_smul] at g
    exact neg_eq_of_add_eq_zero_left g
  unfold Within
  rw [zero_sub,hu]
  constructor
  · rintro ⟨t,e,ht⟩
    have hz : (((t-1/2 : ℚ)) : Phase) = 0 := by rw [AddCircle.coe_sub,e]; exact sub_self _
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℚ)).mp hz
    rw [zsmul_eq_mul,mul_one] at hk
    rcases le_or_gt 0 k with h|h
    · have ha : (0:ℚ) ≤ k := by exact_mod_cast h
      linarith [le_abs_self t]
    · have ha : (k:ℚ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      linarith [neg_le_abs t]
  · intro h
    exact ⟨1/2,rfl,by rwa [abs_of_pos (half_pos zero_lt_one : (0:ℚ)<1/2)]⟩

theorem fitSame {r : ℚ} (hr : 0 ≤ r) (p : Phase) : Within r p p :=
  ⟨0,by rw [sub_self]; rfl,by rwa [abs_zero]⟩

end Dyad
