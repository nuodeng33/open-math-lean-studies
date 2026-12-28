module

public import LogRank.SquareSlotPairing

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

/-- A concrete dimension-free constant at every fixed truncation order. -/
def inversionConstant (d : ℕ) : ℝ := 2312*(1+cap d)

theorem inversion_constant_ge (d : ℕ) : 1 ≤ inversionConstant d := by
  unfold inversionConstant
  linarith [cap_ge d]

theorem inversion_explicit (d : ℕ) (hd : 1 ≤ d) : Inverts d (inversionConstant d) := by
  intro Z hZ f v k hf hv hspan hz hk hkd ε he he' ht
  obtain ⟨N,hN⟩ := boundary he
  obtain ⟨X,hX,hx,hcap⟩ := stage_control (central_of_span hspan) hf hz hk (by omega) he ht hN
  have hb := dot_bound hx hd hf hv hz hX he hN
  have hs := pow_le_pow_left₀ (sq_nonneg _) hb 2
  have hh := (scalar_square ε X).trans (mul_le_mul_of_nonneg_left
    (add_le_add (show ε^2 ≤ ε by nlinarith) hcap) (by norm_num))
  rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_abs]
  apply hs.trans
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by
    unfold inversionConstant
    ring)

/-- Recover a linear pairing from all bounded probes of the quadratic test.
No constant depends on the size of the finite alphabet. -/
theorem inversion (d : ℕ) (hd : 1 ≤ d) : ∃ C : ℝ, 1 ≤ C ∧ Inverts d C :=
  ⟨inversionConstant d,inversion_constant_ge d,inversion_explicit d hd⟩

end LogRank.Square
