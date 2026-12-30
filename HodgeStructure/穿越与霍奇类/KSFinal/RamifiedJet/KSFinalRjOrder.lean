import KSFinalRjBasic

namespace KSFinal
noncomputable section
namespace RamifiedJet
open PowerSeries

variable {K : Type*} [Field K] {q e r D h : ℕ}

theorem exact_order {f : K⟦X⟧} (hq : e ≤ q) (hf : jet K q f = t K q ^ e) :
    f.order = e := by
  rw [t, ← map_pow, same_iff] at hf
  have he : (e : ℕ∞) < (↑(q+1) : ℕ∞) := by
    rw [ENat.natCast_lt_natCast]
    omega
  have hgt : ((X : K⟦X⟧) ^ e).order < (f - X^e).order :=
    (by rw [order_X_pow]; exact he.trans_le hf)
  have hl := order_add_of_order_ne (f - X ^ e) (X ^ e) hgt.ne'
  rw [sub_add_cancel,min_eq_right hgt.le,order_X_pow] at hl
  exact hl

theorem root_divides (hq : e ≤ q) {z : Jet K q} (hz : z ^ r = t K q ^ e) :
    r ∣ e := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective z
  change jet K q f ^ r = _ at hz
  rw [← map_pow] at hz
  have hh := exact_order hq hz
  rw [order_pow,nsmul_eq_mul] at hh
  have eq := congrArg ENat.toNat hh
  simp only [ENat.toNat_mul, ENat.toNat_natCast] at eq
  exact ⟨f.order.toNat,eq.symm⟩

theorem root_iff (K : Type*) [Field K] (hq : e ≤ q) :
    (∃ z : Jet K q, z ^ r = t K q ^ e) ↔ r ∣ e := by
  refine ⟨fun ⟨_,hz⟩ => root_divides hq hz, ?_⟩
  rintro ⟨u,rfl⟩
  exact ⟨t K q ^ u,by rw [← pow_mul,mul_comm]⟩

end RamifiedJet
end
end KSFinal
