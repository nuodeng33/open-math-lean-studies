import BezoutUniform

namespace IntegerAssembly
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
def Relation (n a b c : ℤ) : Prop :=
  n*a+(n+1)*b+(2*n+1)*c=0

def shortPair (n L a b c : ℤ) : Prop :=
  Relation n a b c ∧ (a=0 ∨ b=0 ∨ c=0) ∧ |a|+|b|+|c| ≤ L

theorem ab_eq {n x y : ℤ} (h : n*x+(n+1)*y=0) :
    ∃ z, x=(n+1)*z ∧ y= -n*z := by
  refine ⟨x+y,?_,?_⟩ <;> linarith

theorem ac_eq {n x z : ℤ} (h : n*x+(2*n+1)*z=0) :
    ∃ k, x=(2*n+1)*k ∧ z= -n*k := by
  refine ⟨x+2*z,?_,?_⟩ <;> linarith

theorem bc_eq {n y z : ℤ} (h : (n+1)*y+(2*n+1)*z=0) :
    ∃ k, y=(2*n+1)*k ∧ z= -(n+1)*k := by
  refine ⟨-(y+2*z),?_,?_⟩ <;> linarith

theorem lengthBound {x y a b k : ℤ} (hx : x = a*k) (hy : y = -b*k)
    (ha : 0 < a) (hb : 0 < b) (hk : k ≠ 0) :
    a+b ≤ |x|+|y| := by
  rw [hx,hy,abs_mul,abs_mul,abs_neg,abs_of_pos ha,abs_of_pos hb,←add_mul]
  exact le_mul_of_one_le_right (add_pos ha hb).le (show 1 ≤ |k| from abs_pos.mpr hk)

theorem shortZero {n L a b c : ℤ} (hn : 2 ≤ n) (hl : L < 2*n+1)
    (h : shortPair n L a b c) : a=0 ∧ b=0 ∧ c=0 := by
  obtain ⟨he,hf,hb⟩ := h
  unfold Relation at he
  rcases hf with rfl|rfl|rfl
  · rw [mul_zero,zero_add] at he
    obtain ⟨k,h1,h2⟩ := bc_eq he
    rw [abs_zero] at hb
    by_cases h : k=0
    · simp [h] at h1 h2; exact ⟨rfl,h1,h2⟩
    · have := lengthBound h1 h2 (by omega) (by omega) h
      omega
  · rw [mul_zero,add_zero] at he
    obtain ⟨k,h1,h2⟩ := ac_eq he
    rw [abs_zero] at hb
    by_cases h : k=0
    · simp [h] at h1 h2; exact ⟨h1,rfl,h2⟩
    · have := lengthBound h1 h2 (by omega) (by omega) h
      omega
  · rw [mul_zero,add_zero] at he
    obtain ⟨k,h1,h2⟩ := ab_eq he
    rw [abs_zero] at hb
    by_cases h : k=0
    · simp [h] at h1 h2; exact ⟨h1,h2,rfl⟩
    · have := lengthBound h1 h2 (by omega) (by omega) h
      omega

end
end IntegerAssembly
