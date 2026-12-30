/-! First nonvanishing term of a local integral and the canonical degree test. -/
namespace PrimeSweep

theorem digit_bound (l j : Nat) (hl : 3 ≤ l) :
    j+3 ≤ l^(j+1) := by
  induction j with
  | zero => simp; omega
  | succ j ih =>
    rw [Nat.pow_succ l (j+1)]
    have h := Nat.mul_le_mul ih hl
    omega

theorem integral_bound (l k e : Nat) (hl : 3 ≤ l) (hk : 2 ≤ k)
    (hd : l^e ∣ k) : e+2 ≤ k := by
  have hb := Nat.le_of_dvd (show 0<k by omega) hd
  cases e with
  | zero => exact hk
  | succ j =>
    have h := digit_bound l j hl
    omega

theorem disc_vanishing (l a t rest : Int) (hl : l ≠ 0)
    (h : a*(l*t)+l*l*rest=0) (ht : ∃ b c, t*b+l*c=1) : l ∣ a := by
  obtain ⟨b,c,hb⟩ := ht
  have z : l*(a*t+l*rest)=0 := by grind
  have q : a*t+l*rest=0 := (Int.mul_eq_zero.mp z).resolve_left hl
  refine ⟨a*c-b*rest,?_⟩
  calc
    a = a*1 := by grind
    _ = a*(t*b+l*c) := by rw [hb]
    _ = a*t*b+l*(a*c) := by grind
    _ = l*(a*c-b*rest) := by
      have eq : a*t= -(l*rest) := by omega
      rw [eq]
      grind

theorem growth (d old spots : Nat) (hd : 0<d) (hs : old<spots) :
    d*old<d*spots := Nat.mul_lt_mul_of_pos_left hs hd

theorem impossible_nonzero (d old spots degree zeros : Nat) (hd : 0<d)
    (hs : old<spots) (hg : degree ≤ d*old) (hz : d*spots ≤ zeros)
    (hf : zeros ≤ degree) : False := by
  have h := growth d old spots hd hs
  omega

end PrimeSweep
