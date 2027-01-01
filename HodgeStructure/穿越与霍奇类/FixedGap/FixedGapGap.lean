import FixedGapVolume

namespace FixedGap

open Matrix

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem extract_one {a q : K} (hq : 0 < q) {m : ℕ} (hm : Odd m)
    (h : IsSquare (a * q ^ m)) : IsSquare (a * q) := by
  obtain ⟨r,hr⟩ := hm
  obtain ⟨x,hx⟩ := h
  refine ⟨x / q^r,?_⟩
  rw [hr,pow_succ, mul_comm 2 r,pow_mul,pow_two] at hx
  have hn := pow_ne_zero r hq.ne'
  rw [div_mul_div_comm, ← hx]
  field_simp

theorem only_two {m : ℕ} (hm : ¬ 4 ∣ m) {b : ℕ} (hb : m = b + b) : Odd b := by
  exact Nat.not_even_iff_odd.mp (by rintro ⟨j,hj⟩; apply hm; exact ⟨j,by omega⟩)

end FixedGap
