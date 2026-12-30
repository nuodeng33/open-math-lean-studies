import KSFinalRjOrder
import KSFinalQjCriterion
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Data.Nat.GCD.Basic

namespace KSFinal
noncomputable section
namespace RamifiedPattern
open RamifiedJet

variable {K : Type} [Field K] {q n e a b m N H : ℕ}

open PowerSeries

/-- Over a truncated ring, a zero product need not have a zero factor.
A power with the wrong ramification still has order at most n. -/
theorem mismatch (f : K⟦X⟧) (hd : ¬ a ∣ n) :
    (f^a - X^n).order ≤ (n : ℕ∞) := by
  have h : (f^a).order ≠ (-(X^n : K⟦X⟧)).order := by
    rw [order_neg,order_X_pow,order_pow,nsmul_eq_mul]
    intro he
    have hh := congrArg ENat.toNat he
    simp only [ENat.toNat_mul, ENat.toNat_natCast] at hh
    exact hd ⟨_,hh.symm⟩
  rw [sub_eq_add_neg,order_add_of_order_ne _ _ h,order_neg,order_X_pow]
  exact min_le_right _ _

theorem product_divides {x : Jet K q} (hq : n+n ≤ q)
    (he : (x ^ a - t K q ^ n) * (x ^ b - t K q ^ n) = 0) : a ∣ n ∨ b ∣ n := by
  by_contra! hn
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective x
  change (jet K q f ^ a - jet K q X ^ n) * (jet K q f ^ b - jet K q X ^ n) = 0 at he
  rw [← map_pow, ← map_pow, ← map_pow, ← map_sub, ← map_sub, ← map_mul, vanish_iff,
      order_mul] at he
  have hlo := he.trans (add_le_add (mismatch f hn.1) (mismatch f hn.2))
  rw [← Nat.cast_add,ENat.natCast_le_natCast] at hlo
  omega

theorem product_iff (K : Type) [Field K] (hq : n+n ≤ q) :
    (∃ x : Jet K q, (x ^ a - t K q ^ n) * (x ^ b - t K q ^ n) = 0) ↔
      a ∣ n ∨ b ∣ n := by
  refine ⟨fun ⟨_,hh⟩ => product_divides hq hh, ?_⟩
  have hq' : n ≤ q := by omega
  rintro (ha|hb)
  · obtain ⟨x,hx⟩ := (root_iff K hq').2 ha
    exact ⟨x,by rw [hx,sub_self,zero_mul]⟩
  · obtain ⟨x,hx⟩ := (root_iff K hq').2 hb
    exact ⟨x,by rw [hx,sub_self,mul_zero]⟩

end RamifiedPattern
end
end KSFinal
