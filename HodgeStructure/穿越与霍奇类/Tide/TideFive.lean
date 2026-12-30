import TideSpots

namespace ShortLevel
open Finset
noncomputable section
variable {n : ℕ} [NeZero n]

theorem append_spot {x : Vec n} {i : ZMod n} (hi : x i=0) (z : ℚ) :
    size (spot i z+x) = |z|+size x := by
  rw [←spot_size i z]
  unfold size
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j=i
  · simp [h,hi]
  · simp [spot,h]

theorem five_cost (hn : 5 ≤ n) (i : ZMod n) (a b c d e : ℚ) :
    size (spot (i-2) a+(spot (i-1) b+(spot i c+(spot (i+1) d+spot (i+2) e)))) =
    |a|+(|b|+(|c|+(|d|+|e|))) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩ := distinct_five hn i
  have hd : (spot (i+2) e) (i+1) = 0 := by simp [spot,h10]
  have hc : (spot (i+1) d + spot (i+2) e : Vec n) i = 0 := by simp [spot,h8,h9]
  have hb : (spot i c + (spot (i+1) d+spot (i+2) e) : Vec n) (i-1) = 0 :=
    by simp [spot,h5,h6,h7]
  have ha : (spot (i-1) b+(spot i c+(spot (i+1) d+spot (i+2) e)) : Vec n) (i-2) = 0 :=
    by simp [spot,h1,h2,h3,h4]
  rw [append_spot ha,append_spot hb,append_spot hc,append_spot hd,spot_size]

omit [NeZero n] in
theorem shift_spot (i j : ZMod n) (z : ℚ) : shift j (spot i z) = spot (i-j) z := by
  funext k
  simp [shift,spot,eq_sub_iff_add_eq]

omit [NeZero n] in
theorem scale_spot (i : ZMod n) (z a : ℚ) : a • spot i z = spot i (a*z) := by
  funext k
  simp [spot,mul_ite]

omit [NeZero n] in
theorem spot_add (i : ZMod n) (a b : ℚ) : spot i (a+b) = spot i a+spot i b := by
  funext k
  by_cases h : k=i <;> simp [spot,h]

omit [NeZero n] in
theorem spot_neg (i : ZMod n) (a : ℚ) : spot i (-a) = -spot i a := by
  funext k
  by_cases h : k=i <;> simp [spot,h]

end
end ShortLevel
