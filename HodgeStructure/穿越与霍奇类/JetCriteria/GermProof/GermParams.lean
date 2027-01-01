import GermInverse
import GermTaylor

open PowerSeries
namespace Germ
variable {K : Type*} [Field K] [CharZero K]

/-- Left and right labels correspond to orders two and three. -/
def exponent : Bool → ℕ
 | false => 2
 | true => 3

def source (j : Jet) : Bool → Bool → ℚ
 | false,false => j.c₂
 | false,true => j.c₃
 | true,false => -j.c₂
 | true,true => -j.c₃ / 2

structure Chart (K : Type*) [Field K] [CharZero K] where
  fractions : List ℚ
  small : ∀ x ∈ fractions, 0 < x ∧ x < 1
  len : 4 ≤ fractions.length
  wedge : Bool
  series : Bool → K⟦X⟧
  at_zero : ∀ i, constantCoeff (series i) = 0
  at_one : ∀ i, coeff 1 (series i) = (source (PF fractions) wedge i : K)

namespace Chart
variable (A B : Chart K)

theorem available : ∃ i, IsUnit (coeff 1 (A.series i)) := by
  obtain h|h := regular _ A.small (le_trans (by decide : 2 ≤ 4) A.len)
  · refine ⟨false, ?_⟩
    rw [A.at_one,isUnit_iff_ne_zero,Rat.cast_ne_zero]
    cases A.wedge with
    | false => exact h
    | true => exact neg_ne_zero.mpr h
  · refine ⟨true, ?_⟩
    rw [A.at_one,isUnit_iff_ne_zero,Rat.cast_ne_zero]
    cases A.wedge with
    | false => exact h
    | true => exact div_ne_zero (neg_ne_zero.mpr h) (by decide)

structure Pull (x y : K⟦X⟧) (b c : ℕ) : Prop where
  xb : constantCoeff x = 0
  yc : constantCoeff y = 0
  xo : x.order = b
  yo : y.order = c
  bp : b ≠ 0
  cp : c ≠ 0
  eq : ∀ i, (A.series i).subst x =
      (C (((b:K)/c)^exponent i)) * ((B.series i).subst y : K⟦X⟧)

namespace Pull
variable {A B} {x y : K⟦X⟧} {b c : ℕ} (H : A.Pull B x y b c)
include H

theorem reverse : B.Pull A y x c b := by
  refine ⟨H.yc,H.xb,H.yo,H.xo,H.cp,H.bp,?_⟩
  intro i
  have hn : (b:K) ≠ 0 := Nat.cast_ne_zero.mpr H.bp
  have hm : (c:K) ≠ 0 := Nat.cast_ne_zero.mpr H.cp
  have e : ((c:K)/b)*((b:K)/c) = 1 := by field_simp
  rw [H.eq i]
  change (_ : K⟦X⟧) = C _ * (C _ * _)
  rw [← mul_assoc,← map_mul, ← mul_pow, e, one_pow, map_one, one_mul]

theorem below : y.order ≤ x.order := by
  obtain ⟨i,hi⟩ := A.available
  exact compare_order _ _ x y _ (A.at_zero i) (B.at_zero i) hi H.xb H.yc (H.eq i)

theorem same : b = c := by
  have ho := le_antisymm H.reverse.below H.below
  rw [H.xo,H.yo] at ho
  exact ENat.natCast_inj.mp ho

end Pull
end Chart
end Germ
