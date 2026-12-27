module

public import FixedXC.LibraryPackingCount

/-! A lower bound on the worst-case error of a finite menu of dictionaries.
The exponent uses the linear dimension even for sets in an affine hyperplane. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC.Library

private theorem crossing (d m : ℕ) (hd : 0 < d) (hm : 0 < m) :
    ∃ q : ℕ, 0 < q ∧ m < q^d ∧ q^d ≤ 2^d * m := by
  have hex : ∃ q : ℕ, m < q^d := ⟨m+1, (Nat.lt_succ_self _).trans_le
    (Nat.le_self_pow hd.ne' _)⟩
  let q := Nat.find hex
  have hlo : m < q^d := Nat.find_spec hex
  have hq : 1 < q := by
    by_contra! h
    have hu : q^d ≤ 1 := by simpa using Nat.pow_le_pow_left h d
    omega
  have hp : (q-1)^d ≤ m := le_of_not_gt (Nat.find_min hex (show q-1 < q by omega))
  refine ⟨q, by omega, hlo, ?_⟩
  calc
    q^d ≤ (2*(q-1))^d := Nat.pow_le_pow_left (by omega) _
    _ ≤ 2^d*m := by rw [mul_pow]; exact Nat.mul_le_mul_left _ hp

/-- A compact convex target of linear dimension s incurs a uniform positive
lower bound on j times the (s-w)-th power of the menu error at width w < s. -/
theorem packing_lower {n s w : ℕ} {K : Set (Fin n → ℝ)}
    (hc : IsCompact K) (hn : K.Nonempty) (hv : Convex ℝ K)
    (hr : Set.finrank ℝ K = s) (hw : w < s) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, 1 ≤ j → c ≤ (j : ℝ) * (error K w j)^(s-w) := by
  obtain ⟨C,hC,a,ha,hcap⟩ := Packing.capacity hc hv hr hw
  let d := s-w
  have hd : 0 < d := Nat.sub_pos_of_lt hw
  refine ⟨a^d / (2^d * (C : ℝ)^w), by positivity, fun j hj ↦ ?_⟩
  obtain ⟨q,hq,hlo,hu⟩ := crossing d (j*C^w) hd (Nat.mul_pos hj (pow_pos hC _))
  have hlow : a ≤ (q : ℝ) * error K w j :=
    le_of_not_gt (fun h ↦ hlo.not_ge (hcap j hj q hq h))
  have hu' : (q : ℝ)^d ≤ 2^d * (j * (C : ℝ)^w) := by exact_mod_cast hu
  rw [div_le_iff₀ (by positivity)]
  calc
    a^d ≤ ((q : ℝ) * error K w j)^d := pow_le_pow_left₀ ha.le hlow d
    _ = (q : ℝ)^d * (error K w j)^d := mul_pow _ _ _
    _ ≤ 2^d * (j * (C : ℝ)^w) * (error K w j)^d :=
      mul_le_mul_of_nonneg_right hu' (pow_nonneg (nonnegative hc hn w hj) _)
    _ = _ := by dsimp only [d]; ring

end FixedXC.Library
