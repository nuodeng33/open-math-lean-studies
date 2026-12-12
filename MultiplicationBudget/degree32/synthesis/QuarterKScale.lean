import Mathlib.Tactic

namespace MF25.QuarterKScale

/-- The order identity holds even for zero or negative orders. -/
theorem sixth_order (vδ vr vZ : ℤ) (hr : vδ = 3 * vr) (hz : 2 * vZ = vr) :
    vδ = 6 * vZ := by
  omega

/-- An odd order alone excludes a square, independently of the cubic relation. -/
theorem odd_obstruction (vδ vP : ℤ) (ho : Odd vδ) (hp : 2 * vP = vδ) : False := by
  obtain ⟨n, hn⟩ := ho
  omega

theorem odd_triple (d e : ℕ) (he : Odd e) (hd : d = 3 * e) : Odd d := by
  obtain ⟨n, hn⟩ := he
  exact ⟨3 * n + 1, by omega⟩

theorem count_36 : (3 * 3 * (2 * 2 + 2 * 2) / 2 : ℕ) = 36 := by decide

theorem count_18 : (3 * 3 * 4 / 2 : ℕ) = 18 := by decide

/-- Eliminate Q while leaving the independent cubic unchanged. -/
theorem ninth_recovery {F : Type*} [Field F] (U V B L Q R : F)
    (hV : V ≠ 0) (hB : B ≠ 0) (hL : L ≠ 0) (hQ : Q ≠ 0) :
    (R ^ 3 = U ∧ L ^ 2 / Q = B ∧ V = ((L * Q) ^ 3)⁻¹) ↔
    (R ^ 3 = U ∧ Q = L ^ 2 / B ∧ L ^ 9 = B ^ 3 / V) := by
  have hq : L ^ 2 / Q = B ↔ Q = L ^ 2 / B := by
    rw [div_eq_iff hQ, eq_div_iff hB, mul_comm Q B, eq_comm]
  rw [hq]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro he
  have hc : (L * Q) ^ 3 = L ^ 9 / B ^ 3 := by
    rw [he, ← mul_div_assoc, div_pow]
    ring
  rw [hc, inv_div, eq_div_iff (pow_ne_zero 9 hL), eq_div_iff hV, mul_comm V, eq_comm]

theorem count_126 : (14 * 3 * 9 / 3 : ℕ) = 126 := by decide

#print axioms ninth_recovery
#print axioms count_126
#print axioms sixth_order
#print axioms odd_obstruction
#print axioms odd_triple
#print axioms count_36
#print axioms count_18

end MF25.QuarterKScale
