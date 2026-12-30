import BezoutThree

namespace IntegerAssembly
open Finset
noncomputable section
variable {I : Type*} [Fintype I]
inductive Built (n L : ℤ) : ℤ → ℤ → ℤ → Prop
  | basic {a b c} : shortPair n L a b c → Built n L a b c
  | minus {a b c} : Built n L a b c → Built n L (-a) (-b) (-c)
  | plus {a b c x y z} : Built n L a b c → Built n L x y z → Built n L (a+x) (b+y) (c+z)

theorem divisibility {n L a b c : ℤ} (hn : 2 ≤ n) (hl : L < 3*n+2)
    (h : Built n L a b c) : n ∣ c := by
  induction h with
  | @basic a b c h =>
    obtain ⟨he,hf,hb⟩ := h
    unfold Relation at he
    rcases hf with rfl|rfl|rfl
    · rw [mul_zero,zero_add] at he
      obtain ⟨k,h1,h2⟩ := bc_eq he
      rw [abs_zero] at hb
      by_cases h : k=0
      · simp [h] at h2; rw [h2]; exact dvd_zero _
      · have := lengthBound h1 h2 (by omega) (by omega) h
        omega
    · rw [mul_zero,add_zero] at he
      obtain ⟨k,_,h2⟩ := ac_eq he
      exact ⟨-k,by rw [h2,neg_mul,mul_neg]⟩
    · exact dvd_zero _
  | minus _ ih => exact dvd_neg.mpr ih
  | plus _ _ h1 h2 => exact dvd_add h1 h2

theorem firstPair {n : ℤ} (hn : 2 ≤ n) (L : ℤ) :
    (∃ a b c, shortPair n L a b c ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)) ↔ 2*n+1 ≤ L := by
  constructor
  · rintro ⟨a,b,c,h,hx⟩
    by_contra! hl
    have he := shortZero hn hl h
    omega
  · intro h
    refine ⟨n+1,-n,0,⟨?_,by omega,?_⟩,by omega⟩
    · unfold Relation; ring
    · rw [abs_of_pos (by omega),abs_neg,abs_of_pos (by omega),abs_zero]
      omega

theorem targetBuilt {n : ℤ} (hn : 2 ≤ n) (L : ℤ) :
    Built n L 1 1 (-1) ↔ 3*n+2 ≤ L := by
  constructor
  · intro h
    by_contra! hl
    have hd := divisibility hn hl h
    have he : n ∣ 1 := by simpa using hd
    have h1 := Int.le_of_dvd (by decide : (0:ℤ) < 1) he
    omega
  · intro h
    have ab : Built n L (n+1) (-n) 0 := by
      apply Built.basic
      refine ⟨by unfold Relation; ring,by omega,?_⟩
      rw [abs_of_pos (by omega),abs_neg,abs_of_pos (by omega),abs_zero]
      omega
    have ac : Built n L (2*n+1) 0 (-n) := by
      apply Built.basic
      refine ⟨by unfold Relation; ring,by omega,?_⟩
      rw [abs_of_pos (by omega),abs_zero,abs_neg,abs_of_pos (by omega)]
      omega
    have bc : Built n L 0 (2*n+1) (-(n+1)) := by
      apply Built.basic
      refine ⟨by unfold Relation; ring,by omega,?_⟩
      rw [abs_zero,abs_of_pos (by omega),abs_neg,abs_of_pos (by omega)]
      omega
    convert (bc.plus ac.minus).plus (ab.plus ab) using 1 <;> ring

end
end IntegerAssembly
