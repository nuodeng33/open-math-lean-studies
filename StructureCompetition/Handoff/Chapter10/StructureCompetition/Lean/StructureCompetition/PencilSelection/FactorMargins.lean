module

public import StructureCompetition.PencilSelection.ComplexPosition

/-!
# Quantitative guard margins on the normalized box

PAIR-OBSTRUCTION.md §4. Use the same checked Laurent recursion and
mixed determinant as the qualitative exclusion. The third guard is
written first in its normalized form χ.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def marginTest (x : CheckedScalar) (n k : ℕ) :=
  let a := exactDyad ((n:ℤ)*jetUnit)
  let b := exactDyad ((k:ℤ)*jetUnit)
  ((a*x).sq-b.sq).positive

def factorMargins (z : InBox) :=
  marginTest (commonLaurent z 6) 25 3 && marginTest (commonLaurent z 7) 50 3 &&
    marginTest (checkedChi z) 5 1 && marginTest (commonMinor z) 2500 1

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem margins_checked (z : InBox) : factorMargins z = true := by
  change factorMargins midSeed = true
  decide +kernel

theorem margin_bound {x : CheckedScalar} {n k : ℕ} (hn : 0<n)
    (ht : marginTest x n k = true) : (k:ℝ)/n < |x.val| := by
  have he (a : ℕ) : (exactDyad ((a:ℤ)*jetUnit)).val = a := by
    simp only [exactDyad,jetScalar,Int.cast_mul,Int.cast_natCast,
      mul_div_cancel_right₀ _ jetUnit_pos.ne']
  have hh : 0 < ((exactDyad ((n:ℤ)*jetUnit)).val*x.val)^2-
      (exactDyad ((k:ℤ)*jetUnit)).val^2 := CheckedScalar.pos ht
  rw [he,he,sub_pos] at hh
  rw [div_lt_iff₀ (by positivity : 0<(n:ℝ))]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  rw [mul_comm |x.val|,mul_pow,sq_abs,← mul_pow]
  exact hh

end
end StructureCompetition.PencilSelection
