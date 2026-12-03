import Mathlib.Tactic

namespace MF25.TiltedPacketResolvent

/-- The quadratic-factor test for the sum of two roots of a trace -1 quartic. -/
theorem pair_resolution {K : Type*} [Field K] (s u v w : K)
    (hs : 1+2*s ≠ 0) :
    (∃ r t : K, r+t=u ∧ (1+s)*r-s*t=v ∧ r*t=w) ↔
      (v+s*u)*((1+s)*u-v)=(1+2*s)^2*w := by
  constructor
  · rintro ⟨r,t,rfl,rfl,rfl⟩
    ring
  · intro h
    let d := 1+2*s
    let r := (v+s*u)/d
    let t := ((1+s)*u-v)/d
    have hd : d ≠ 0 := hs
    have hr : r*d=v+s*u := div_mul_cancel₀ _ hd
    have ht : t*d=(1+s)*u-v := div_mul_cancel₀ _ hd
    refine ⟨r,t,?_,?_,?_⟩
    · apply mul_right_cancel₀ hd
      dsimp [d] at hr ht ⊢
      linear_combination hr+ht
    · apply mul_right_cancel₀ hd
      dsimp [d] at hr ht ⊢
      linear_combination (1+s)*hr-s*ht
    · apply mul_right_cancel₀ (pow_ne_zero 2 hd)
      calc r*t*d^2 = (r*d)*(t*d) := by ring
           _ = (v+s*u)*((1+s)*u-v) := by rw [hr,ht]
           _ = w*d^2 := by rw [h]; ring

/-- The active residue directions of order 2, 3, 6 at infinity. -/
theorem large_root_degree :
    (60+864+2880+3120+900 - (18*2+4*3+2*6) : ℤ)=12*647 ∧
    (135+3*105+3*58+23 : ℕ)=647 ∧ Odd (647:ℕ) := by decide

end MF25.TiltedPacketResolvent
#print axioms MF25.TiltedPacketResolvent.pair_resolution
#print axioms MF25.TiltedPacketResolvent.large_root_degree
