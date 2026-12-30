import SheetsBudget

namespace IntegralSheets
open Matrix Finset
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

variable {κ : Type*} [Fintype κ] {L : Submodule ℤ (ι → ℤ)} {M : Matrix ι κ ℤ}

def period (L : Submodule ℤ (ι → ℤ)) (v : ι → ℤ) : ℕ :=
    addOrderOf (L.mkQ v)

omit [Fintype ι] [DecidableEq ι] in
theorem divides {L : Submodule ℤ (ι → ℤ)} {v : ι → ℤ} {d : ℕ} :
    period L v ∣ d ↔ (d : ℤ) • v ∈ L := by
  rw [period,addOrderOf_dvd_iff_nsmul_eq_zero,← map_nsmul,
    Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero,natCast_zsmul]

omit [Fintype ι] [DecidableEq ι] in
theorem exact_time (L : Submodule ℤ (ι → ℤ)) (v : ι → ℤ) :
    (period L v : ℤ) • v ∈ L := divides.mp (dvd_refl _)

omit [Fintype ι] [DecidableEq ι] in
theorem indivisible (hm : frame L M) {v : ι → ℤ}
    {t : ℕ} (ht : 0 < t) (hp : period L v = t)
    {x : κ → ℤ} (hx : M *ᵥ x = (t : ℤ) • v)
    {p : ℕ} (hpr : p.Prime) (hd : p ∣ t) :
    ∃ i, ¬(p : ℤ) ∣ x i := by
  by_contra! hn
  choose y hy using hn
  have he : x = (p : ℤ) • y := funext hy
  obtain ⟨r,rfl⟩ := hd
  rw [he,mulVec_smul,Nat.cast_mul,mul_smul] at hx
  have hr := remove_int (show (p : ℤ) ≠ 0 by exact_mod_cast hpr.ne_zero) hx
  have hw := (hm.2 _).mpr ⟨_,hr⟩
  have hu := divides.mpr hw
  rw [hp] at hu
  have hrp : 0 < r := (Nat.mul_pos_iff_of_pos_left hpr.pos).mp ht
  exact (not_lt_of_ge (Nat.le_of_dvd hrp hu)) (by simpa using Nat.mul_lt_mul_of_pos_right hpr.one_lt hrp)

end
end IntegralSheets
